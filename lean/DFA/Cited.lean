import DFA.Families

/-!
# Literature used by the main proof

The declaration below packages several classical facts in the notation
of this project. Its complete proposition is in Families.lean. The
correspondence with the sources, including the small isomorphisms and
twisted field factors, is detailed in §§2, 6 and Appendix A of the note
on the group inputs.

* Classification, low-rank coincidences and classical models —
  R. A. Wilson, The Finite Simple Groups (2009), DOI 10.1007/978-1-84800-988-2.
  See also Kleidman and Liebeck, The Subgroup Structure of the Finite
  Classical Groups (1990), Chapter 5.
* Family.orders — Conway et al., Atlas of Finite Groups (1985),
  Tables 5 and 6, and the ATLAS of Finite Group Representations,
  https://brauer.maths.qmul.ac.uk/Atlas/v3/ (the finite list).
  Compare Garge (2005), p. 415, DOI 10.1007/BF02829803.
* Outer factors — Steinberg (1960), §§3.2–3.6, DOI 10.4153/CJM-1960-054-6,
  and Broto, Møller and Oliver (2019), Definition 3.3 and Theorem 3.4,
  DOI 10.1090/memo/1267.
* Models.Root — Broto, Møller and Oliver, Notation 2.2(B), proof of
  Proposition 2.5 and Definition 3.1, with a fixed simple root in the
  split, triality and twisted E₆ cases.
* Suzuki.Model and the two direct products Models.SmallRee and
  Models.LargeRee — R. A. Wilson (2013), §§4.2, 6.1, 8.1, 9.3, 9.4,
  DOI 10.1112/plms/pds091.

The explicit constructions in Coverage.standard, and the estimates of
orders, degrees and diameters, are proved independently of this file.
-/

namespace DFA.Cited

/-- Classification with order formulas and standard realizations.
This is the sole external mathematical axiom used by DFA.Paper. -/
axiom finiteSimpleGroups : Verification.Coverage

end DFA.Cited
