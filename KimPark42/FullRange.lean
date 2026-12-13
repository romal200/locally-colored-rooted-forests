import KimPark42.PackedProof
import KimPark42.Rows

namespace KimPark.Fast

theorem valid0 : Rec.Valid table0 0 1023 := checked init0 forest0 group0
theorem valid3 : Rec.Valid table3 3 1023 := checked init3 forest3 group3
theorem valid4 : Rec.Valid table4 4 1023 := checked init4 forest4 group4
theorem valid5 : Rec.Valid table5 5 1023 := checked init5 forest5 group5
theorem valid6 : Rec.Valid table6 6 1023 := checked init6 forest6 group6
theorem valid7 : Rec.Valid table7 7 1023 := checked init7 forest7 group7
theorem valid8 : Rec.Valid table8 8 1023 := checked init8 forest8 group8
end KimPark.Fast

namespace KimPark.Rec
open KimPark.Fast

/-- Small caps use their own verified tables. At larger caps a sandwich
between cap 8 and the unrestricted table suffices. -/
theorem finiteRange {m : Nat} (hm : 3 ≤ m) (D : Model) (hd : Valid D m 1023) :
    ∀ n ≤ 1023, Desired (D.f n) (D.h m n) n := by
  by_cases h3 : m = 3
  · subst m
    exact separated (by decide) le_rfl (Or.inl le_rfl) valid3 valid3 sep3 D hd
  by_cases h4 : m = 4
  · subst m
    exact separated (by decide) le_rfl (Or.inl le_rfl) valid4 valid4 sep4 D hd
  by_cases h5 : m = 5
  · subst m
    exact separated (by decide) le_rfl (Or.inl le_rfl) valid5 valid5 sep5 D hd
  by_cases h6 : m = 6
  · subst m
    exact separated (by decide) le_rfl (Or.inl le_rfl) valid6 valid6 sep6 D hd
  by_cases h7 : m = 7
  · subst m
    exact separated (by decide) le_rfl (Or.inl le_rfl) valid7 valid7 sep7 D hd
  exact separated (by decide) (by omega) (Or.inr rfl) valid8 valid0 sep8 D hd

#print axioms finiteRange
end KimPark.Rec
