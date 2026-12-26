module

public import MandelbrotArea.LowTipsBasic

/-!
# Continuous chords between moving tips in the disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x y : ℂ}

public theorem tipLine_zero (x y : ℂ) : tipLine x y 0 = x := by
  simp [tipLine]

public theorem tipLine_one (x y : ℂ) : tipLine x y 1 = y := by
  simp [tipLine]

public theorem tipLine_self (x : ℂ) (t : I) : tipLine x x t = x := by
  rw [tipLine,← add_smul,sub_add_cancel,one_smul]

public theorem tipLine_in (a : x ∈ disk) (b : y ∈ disk) (t : I) : tipLine x y t ∈ disk :=
  convex_ball (0:ℂ) 1 a b (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)

public theorem tipLine_cont {Z : Type*} [TopologicalSpace Z] {a b : Z → ℂ} {t : Z → I}
    (p : Continuous a) (q : Continuous b) (u : Continuous t) :
    Continuous (fun z => tipLine (a z) (b z) (t z)) := by
  have v := continuous_subtype_val.comp u
  exact ((continuous_const.sub v).smul p).add (v.smul q)

@[expose] public def tipChord (x y : ℂ) : C(I,ℂ) :=
  ⟨tipLine x y,tipLine_cont continuous_const continuous_const continuous_id⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
