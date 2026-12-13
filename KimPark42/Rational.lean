import KimPark42.FullRange
import KimPark42.Exact

noncomputable section
namespace KimPark.Table
open Poly

def top := Fast.table0
def bot := Fast.table3
def T (D : Rec.Model) (m k : ℕ) := D.h m (k-1)

theorem top_ok : Rec.Valid top 0 40 := fun n hn => Fast.valid0 n (by omega)
theorem bot_ok : Rec.Valid bot 3 11 := fun n hn => Fast.valid3 n (by omega)

set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false

theorem upper :
    pack (T top 0) 40 24 (0.248:ℝ) + 0.0000025 ≤ 0.0395 ∧
    pack top.f 40 24 (0.248:ℝ) + 0.0000025 ≤ 0.0418 ∧
    wt (T top 0) 40 24 (0.248:ℝ) + 0.0000025 ≤ 0.093 ∧
    wt top.f 40 24 (0.248:ℝ) + 0.0000025 ≤ 0.104 := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (add_le_add (Exact.pack_up (T top 0) 394975 (by decide +kernel))
      (le_refl _)).trans (by norm_num)
  · exact (add_le_add (Exact.pack_up top.f 417975 (by decide +kernel))
      (le_refl _)).trans (by norm_num)
  · exact (add_le_add (Exact.wt_up (T top 0) 929975 (by decide +kernel))
      (le_refl _)).trans (by norm_num)
  · exact (add_le_add (Exact.wt_up top.f 1039975 (by decide +kernel))
      (le_refl _)).trans (by norm_num)

theorem lower :
    0.0375 ≤ pack (T bot 3) 4 7 (0.243:ℝ) ∧
    0.067 ≤ part bot.f 4 2 (0.243:ℝ) ∧
    0.014 ≤ part bot.f 4 3 (0.243:ℝ) ∧
    0.056 ≤ part bot.f 4 2 (0.238:ℝ) := by
  refine ⟨Exact.pack_lo _ (by decide +kernel),?_,?_,?_⟩
  · have h := Exact.part_lo bot.f 2 243 670 (by decide +kernel)
    norm_num at h ⊢
    exact h
  · have h := Exact.part_lo bot.f 3 243 140 (by decide +kernel)
    norm_num at h ⊢
    exact h
  · have h := Exact.part_lo bot.f 2 238 560 (by decide +kernel)
    norm_num at h ⊢
    exact h

theorem sharpTable : bot.f 10 = 17200 ∧ bot.h 3 10 = 34395 ∧
    bot.f 11 = 61403 ∧ bot.h 3 11 = 123998 := by decide +kernel

#print axioms upper
#print axioms lower
#print axioms sharpTable
end KimPark.Table
