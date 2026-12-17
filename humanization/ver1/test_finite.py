"""Independent small-case checks for the pair argument and both rank estimates.

Uses only Python's standard library. None of the proofs depends on this file.
"""

from collections import Counter
from itertools import product
import unittest


def words(d):
    return ("".join(z) for z in product("01", repeat=d))


def tables(k):
    maps = list(product(range(k), repeat=k))
    return product(maps, repeat=2)


def run(table, start, word):
    for bit in word:
        start = table[int(bit)][start]
    return start


def action(table, word):
    return tuple(run(table, p, word) for p in range(len(table[0])))


def code(block, word):
    return block + "".join(bit + block for bit in word)


def reachable(table, start):
    """All pairs reachable by reading the same word from the two starts."""
    seen, stack = {start}, [start]
    while stack:
        p, q = stack.pop()
        for f in table:
            nxt = (f[p], f[q])
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return seen


def prefix_path(word):
    n = len(word)
    sink = n + 1
    return tuple(tuple(i + 1 if i < n and word[i] == b else sink for i in range(n + 2))
                 for b in "01")


class FiniteChecks(unittest.TestCase):
    def test_closed_pairs(self):
        # A start belongs to a closed component iff every reached pair can return.
        total = distinct = 0
        for table in tables(3):
            paths = {s: reachable(table, s) for s in product(range(3), repeat=2)}
            for (p, q), targets in paths.items():
                total += 1
                if p != q and all((p, q) in paths[t] for t in targets):
                    distinct += 1
                    self.assertFalse(any(x == y for x, y in targets))
        self.assertEqual(total, 729 * 9)
        self.assertGreater(distinct, 0)
        # Merely being in a strongly connected component would not suffice.
        table = ((0, 0), (0, 1))
        self.assertIn((0, 0), reachable(table, (0, 1)))
        self.assertNotIn((0, 1), reachable(table, (0, 0)))

    def test_small_image(self):
        # On two states f^3 = f, so 0001 and 0111 act alike.
        u, v = "0001", "0111"
        for table in tables(2):
            self.assertEqual(action(table, u), action(table, v))
        for block in ("01", "".join(words(2))):
            x, y = code(block, u), code(block, v)
            self.assertNotEqual(x, y)
            self.assertEqual(len(x), len(block) + (1 + len(block)) * 4)
            self.assertEqual(len(x), len(y))
            self.assertEqual(Counter(code(block, u + v)), Counter(code(block, v + u)))
            m = 1 if block == "01" else 2
            hits = outside = 0
            for table in tables(4):
                image = set(action(table, block))
                if len(image) <= 2:
                    hits += 1
                    for p in image:
                        for bit in "01":
                            self.assertIn(run(table, p, bit + block), image)
                    self.assertEqual(action(table, x), action(table, y))
                elif action(table, x) != action(table, y):
                    outside += 1
                for z in words(m):
                    self.assertLessEqual(len(image), len(set(action(table, z))))
            self.assertGreater(hits, 0)
            self.assertGreater(outside, 0)

    def test_prefix_endpoint(self):
        # Every occurrence of z, including an overlapping one, contributes one
        # live state in addition to the sink. Check every binary word through 7.
        for n in range(1, 8):
            for word in words(n):
                table = prefix_path(word)
                self.assertEqual(run(table, 0, word), n)
                for other in words(n):
                    if other != word:
                        self.assertNotEqual(run(table, 0, other), n)
                for d in range(1, n + 1):
                    counts = Counter(word[i:i+d] for i in range(n-d+1))
                    ranks = {z: len(set(action(table, z))) for z in words(d)}
                    self.assertTrue(all(r == 1 + counts[z] for z, r in ranks.items()))
                    self.assertLessEqual(min(ranks.values()), 1 + (n-d+1) // 2**d)
                    if d == n.bit_length()-1:
                        self.assertLessEqual(min(ranks.values()), 2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
