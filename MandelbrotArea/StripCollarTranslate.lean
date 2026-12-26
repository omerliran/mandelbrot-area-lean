module

public import MandelbrotArea.StripCollarBasic
import Mathlib.Algebra.Ring.Periodic

/-!
# Integer translation in the lifted collar and along its boundary
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {x L₀ R₀ : ℂ} {P u g : ℂ → ℂ} {ε k : ℝ}

private lemma translate_int {f : ℂ → ℂ} {c : ℂ}
    (step : ∀ m : ℤ, f (x + m + 1) = f (x + m) + c) (n : ℤ) :
    f (x + n) = f x + n * c := by
  have h : Periodic (fun m : ℤ => f (x + m) - m * c) 1 := by
    intro m
    simp only [Int.cast_add,Int.cast_one,← add_assoc,step,add_mul,one_mul,
      add_sub_add_right_eq_sub]
  apply sub_eq_iff_eq_add.mp
  simpa using h.int_mul_eq n

public theorem Circuit.int_base (d : Circuit P u ε L₀ R₀ k g) (i : x ∈ axis) (n : ℤ) :
    adjust L₀ R₀ u (x + (n:ℂ)) = adjust L₀ R₀ u x + (n:ℂ) * (stride k:ℂ) := by
  refine translate_int (fun m => d.base_step ?_) n
  simpa [axis] using i

public theorem Circuit.int_upper (d : Circuit P u ε L₀ R₀ k g) (a : Bank ε u)
    (i : x ∈ band ε) (n : ℤ) :
    adjust L₀ R₀ u (x + (n:ℂ)) = adjust L₀ R₀ u x + (n:ℂ) * (stride k:ℂ) :=
  translate_int (fun m => d.upper_step a (band_add i m)) n

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
