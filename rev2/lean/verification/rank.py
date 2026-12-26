"""Independent finite checks of the two constructions in Theorem 15.1.

Use strings and explicit transition tables. Count overlapping endpoints
by slicing, then compare with a letter-by-letter simulation. The test
includes all states of a second, small simulation, even unreachable ones.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
import json


@cache
def words(n):
    return tuple(map("".join, product("01", repeat=n)))


def through(n):
    return [u for i in range(n + 1) for u in words(i)]


def tables(k):
    for data in product(range(k), repeat=2 * k):
        yield data[:k], data[k:]


def run(table, u, state=0):
    for bit in u:
        state = table[bit == "1"][state]
    return state


def key(u, v):
    return (u, v) if u < v else (v, u)


def separators(n):
    # Every initial state can be renamed 0. Any two different outputs
    # can be separated by accepting just one of them. Split the classes
    # that still agree on every table seen so far, in order of size.
    inputs = through(n)
    classes = [inputs]
    first = {}
    for k in range(2, 5):
        for table in tables(k):
            pending = []
            for group in classes:
                parts = [[] for _ in range(k)]
                for u in group:
                    parts[run(table, u)].append(u)
                for left, right in combinations(parts, 2):
                    for u, v in product(left, right):
                        first[key(u, v)] = table
                pending.extend(p for p in parts if len(p) > 1)
            classes = pending
            if not classes:
                assert len(first) == len(inputs) * (len(inputs) - 1) // 2
                return first
    raise AssertionError("Increase the search range")


def cuts(w, z):
    hits = [i for i in range(len(z), len(w) + 1) if w[i - len(z):i] == z]
    return [w[i:j] for i, j in zip([0] + hits, hits + [len(w)], strict=True)]


def simulate(table, n, z, chosen, w, start=(0, "", "")):
    state, suffix, piece = start
    for bit in w:
        suffix = (suffix + bit)[-len(z):]
        piece += bit
        if suffix == z:
            state, piece = table[piece == chosen][state], ""
        else:
            piece = piece[:n]
    return state, suffix, piece


def upper(first, result):
    # Choose a factor with minimum combined count, then preserve one
    # differing position if the two lists have the same length.
    for n in range(1, 7):
        for d in range(1, n + 1):
            cap = 1 + 2 * (n + 1 - d) // 2**d
            for u, v in combinations(words(n), 2):
                count = Counter(w[i:i+d] for w in (u, v) for i in range(n - d + 1))
                z = min(words(d), key=lambda a: count[a])
                left, right = cuts(u, z), cuts(v, z)
                assert "".join(left) == u and "".join(right) == v
                assert len(left) + len(right) == count[z] + 2 <= cap + 1
                chosen = next((a for a, b in zip(left, right) if a != b), None)
                x, y = ("".join("1" if a == chosen else "0" for a in row)
                        for row in (left, right))
                assert x != y and max(len(x), len(y)) <= cap
                table = first[key(x, y)]
                for w, code in ((u, x), (v, y)):
                    state, _, last = simulate(table, n, z, chosen, w)
                    assert table[last == chosen][state] == run(table, code)
                    result["empty_final_pieces"] += last == ""
                assert run(table, x) != run(table, y)
                result["upper_pair_lengths"] += 1
                result["unequal_cut_counts"] += len(x) != len(y)


def all_states(result):
    # Include a direct overlap example that fails if the suffix is cleared.
    assert cuts("000", "00") == ["00", "0", ""]
    table = ((0, 1), (1, 0))
    assert simulate(table, 3, "00", "0", "000") == (1, "00", "")
    for d in range(1, 5):
        n = d + 1
        for z in words(d):
            states = product(range(2), through(d), through(n))
            image = set()
            for start in states:
                end = simulate(table, n, z, z, z, start)
                assert end[1:] == (z, "")
                image.add(end)
                result["arbitrary_starts"] += 1
            assert len(image) <= 2
            result["reset_words"] += 1


def de_bruijn(d):
    # Euler tour on the words of length d-1, independently of Lean's
    # proof by joining cycles of a shift permutation on d-letter words.
    edges = {v: ["1", "0"] for v in words(d - 1)}
    stack, tour = [("0" * (d - 1), "")], []
    while stack:
        v, incoming = stack[-1]
        if edges[v]:
            bit = edges[v].pop()
            stack.append(((v + bit)[1:], bit))
        else:
            tour.append(incoming)
            stack.pop()
    block = "0" * (d - 1) + "".join(reversed(tour))
    assert len(block) == 2**d + d - 1
    assert all(z in block for z in through(d))
    return block


def lower(first, result):
    for d in range(1, 5):
        block = de_bruijn(d)
        for m in range(1, 6):
            # Nonzero padding, including the largest remainder.
            n = len(block) + (len(block) + 1) * m + len(block)
            assert (n - len(block)) // (len(block) + 1) == m
            code = {u: block + "".join(b + block for b in u) + "0" * len(block)
                    for u in words(m)}
            assert len(set(code.values())) == 2**m
            assert all(len(x) == n for x in code.values())
            pairs = [(u, v, len(first[key(u, v)][0])) for u, v in combinations(words(m), 2)]
            for u, v, _ in pairs:
                if u.count("1") == v.count("1"):
                    assert code[u].count("1") == code[v].count("1")
                    result["balance_checks"] += 1
            for k in range(1, 4):
                for table in tables(k):
                    rank = min(len({run(table, z, i) for i in range(k)}) for z in through(d))
                    # Test the actual padded inputs at all starts. Computing
                    # the output tuples once saves work across pairs.
                    needed = [(u, v) for u, v, price in pairs if rank < price]
                    if not needed:
                        continue
                    outputs = {u: tuple(run(table, w, i) for i in range(k))
                               for u, w in code.items()}
                    for u, v in needed:
                        assert outputs[u] == outputs[v]
                    result["lower_pair_table_checks"] += len(needed)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    first = separators(7)
    result = Counter()
    result["exact_pair_prices"] = len(first)
    upper(first, result)
    all_states(result)
    lower(first, result)
    print(json.dumps(dict(result), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
