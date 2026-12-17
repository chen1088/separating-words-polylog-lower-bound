import DFA.Families

/-!
Concrete checks on the order and outer index in the classification input.
Each row requires a proof of the actual Family.orders predicate.
The names are for comparison with GAP. They carry no mathematical content.
The full finite table and these samples are exported to group_orders.py.
-/

open DFA.Verification DFA.Verification.Catalogue

private def sample (name : String) (F : Family) (o b : ℕ) (_ : F.orders o b) :
    String × ℕ × ℕ := (name, o, b)

local macro "test_order " p:num : tactic =>
  `(tactic| (refine ⟨⟨by decide, $p, by decide, by decide⟩, ?_⟩; decide))

#eval finiteCases

private def samples : List (String × ℕ × ℕ) := [
  sample "L2(8)" (.line 8 3)
    504 3 (by test_order 2),
  sample "L2(11)" (.line 11 1)
    660 2 (by test_order 11),
  sample "L2(25)" (.line 25 2)
    7800 4 (by test_order 5),
  sample "L2(32)" (.line 32 5)
    32736 5 (by test_order 2),
  sample "L3(3)" (.linear 3 1 3 false)
    5616 2 (by test_order 3),
  sample "L3(4)" (.linear 4 2 3 false)
    20160 12 (by test_order 2),
  sample "L3(7)" (.linear 7 1 3 false)
    1876896 6 (by test_order 7),
  sample "L4(5)" (.linear 5 1 4 false)
    7254000000 8 (by test_order 5),
  sample "L5(2)" (.linear 2 1 5 false)
    9999360 2 (by test_order 2),
  sample "L5(4)" (.linear 4 2 5 false)
    258492255436800 4 (by test_order 2),
  sample "U3(3)" (.linear 3 1 3 true)
    6048 2 (by test_order 3),
  sample "U3(5)" (.linear 5 1 3 true)
    126000 6 (by test_order 5),
  sample "U4(2)" (.linear 2 1 4 true)
    25920 2 (by test_order 2),
  sample "U4(3)" (.linear 3 1 4 true)
    3265920 8 (by test_order 3),
  sample "U5(4)" (.linear 4 2 5 true)
    53443952640000 20 (by test_order 2),
  sample "S4(4)" (.symplectic 4 2 2 false)
    979200 4 (by test_order 2),
  sample "S4(5)" (.symplectic 5 1 2 false)
    4680000 2 (by test_order 5),
  sample "S6(2)" (.symplectic 2 1 3 false)
    1451520 1 (by test_order 2),
  sample "S6(3)" (.symplectic 3 1 3 false)
    4585351680 2 (by test_order 3),
  sample "O7(3)" (.symplectic 3 1 3 true)
    4585351680 2 (by test_order 3),
  sample "O7(5)" (.symplectic 5 1 3 true)
    228501000000000 2 (by test_order 5),
  sample "O8+(2)" (.orthogonal 2 1 4 false)
    174182400 6 (by test_order 2),
  sample "O8-(2)" (.orthogonal 2 1 4 true)
    197406720 2 (by test_order 2),
  sample "O8+(3)" (.orthogonal 3 1 4 false)
    4952179814400 24 (by test_order 3),
  sample "O8-(3)" (.orthogonal 3 1 4 true)
    10151968619520 4 (by test_order 3),
  sample "O10+(3)" (.orthogonal 3 1 5 false)
    1289512799941305139200 4 (by test_order 3),
  sample "O10-(3)" (.orthogonal 3 1 5 true)
    650084965259666227200 8 (by test_order 3),
  sample "O10+(5)" (.orthogonal 5 1 5 false)
    6807663884896875000000000000000 8 (by test_order 5),
  sample "O10-(5)" (.orthogonal 5 1 5 true)
    13624044368878125000000000000000 4 (by test_order 5),
  sample "O12+(4)" (.orthogonal 4 2 6 false)
    5081732431326820541485324550799360000000 4 (by test_order 2),
  sample "O12-(4)" (.orthogonal 4 2 6 true)
    5084214351928201162018406516391936000000 4 (by test_order 2),
  sample "G2(3)" (.exceptionalType 3 1 .G2)
    4245696 2 (by test_order 3),
  sample "G2(5)" (.exceptionalType 5 1 .G2)
    5859000000 1 (by test_order 5),
  sample "G2(9)" (.exceptionalType 9 2 .G2)
    22594320403200 4 (by test_order 3),
  sample "3D4(2)" (.exceptionalType 2 1 .triality)
    211341312 3 (by test_order 2),
  sample "3D4(3)" (.exceptionalType 3 1 .triality)
    20560831566912 3 (by test_order 3),
  sample "2F4(8)" (.exceptionalType 8 3 .largeRee)
    264905352699586176614400 3 (by test_order 2),
  sample "F4(2)" (.exceptionalType 2 1 .F4)
    3311126603366400 2 (by test_order 2),
  sample "F4(3)" (.exceptionalType 3 1 .F4)
    5734420792816671844761600 1 (by test_order 3),
  sample "E6(2)" (.exceptionalType 2 1 .E6)
    214841575522005575270400 2 (by test_order 2),
  sample "E6(4)" (.exceptionalType 4 2 .E6)
    28509570260447546701277873018380921822248960000 12 (by test_order 2),
  sample "2E6(2)" (.exceptionalType 2 1 .twistedE6)
    76532479683774853939200 6 (by test_order 2),
  sample "2E6(3)" (.exceptionalType 3 1 .twistedE6)
    14636855916969695633965120680532377600 2 (by test_order 3),
  sample "E7(2)" (.exceptionalType 2 1 .E7)
    7997476042075799759100487262680802918400 1 (by test_order 2),
  sample "E7(3)" (.exceptionalType 3 1 .E7)
    1271375236818136742240479751139021644554379203770766254617395200 2 (by test_order 3),
  sample "E8(2)" (.exceptionalType 2 1 .E8)
    337804753143634806261388190614085595079991692242467651576160959909068800000 1 (by test_order 2),
  sample "R(27)" (.smallRee 27 3)
    10073444472 3 (by test_order 3),
  sample "Sz(8)" (.suzuki 8 3)
    29120 3 (by test_order 2),
  sample "Sz(32)" (.suzuki 32 5)
    32537600 5 (by test_order 2)
]

#eval samples
