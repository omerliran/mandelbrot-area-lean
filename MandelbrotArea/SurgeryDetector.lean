module

public import MandelbrotArea.SurgerySignal
public import MandelbrotArea.SurgeryGeometric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A root detector with length proportional to log growth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Detector

variable {X : Fin k → ℂ}

public lemma Reduction.moments (q : Reduction f g X n) (i : Fin k) (m : ℕ) :
    ∑ j, (X i / X j)^(m+1) =
      X i ^ (m+1) * logarithmic g m - X i ^ (m+1) * logarithmic f m := by
  rw [← q.split,mul_add,add_sub_cancel_left,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_pow,div_eq_mul_inv]

/-- If a zero lies at radius at most 1/32, it is detected by the
finite test. Univalence and a bound on the total degree are unnecessary. -/
public theorem Control.complete (b : Control f n) (h : ‖z‖ ≤ 1/32) (e : f z = 0) :
    signal f n := by
  by_contra y
  unfold signal at y
  push Not at y
  have d : ‖z‖ < 1/4 := by linarith
  have s := b.exists_step e d
  obtain ⟨k,X,g,q⟩ := b.peel
  obtain ⟨j,a⟩ := q.finds z d e
  obtain ⟨i,_,l⟩ := Finset.univ.exists_min_image (fun i ↦ ‖X i‖) ⟨j,Finset.mem_univ _⟩
  have u : ‖X i‖ ≤ 1/32 := (l j (Finset.mem_univ _)).trans (a.symm ▸ h)
  have v (j : Fin k) : ‖X i / X j‖ ≤ 1 := by
    rw [norm_div,div_le_one (norm_pos_iff.mpr (q.proper j))]
    exact l j (Finset.mem_univ _)
  obtain ⟨m,w,t⟩ := geometric_peak q.left v i (div_self (q.proper i))
  rw [q.moments] at t
  have b₁ := suppress u (y m w)
  have b₂ := suppress u (q.control.weak s q.free m)
  exact t.not_ge ((norm_sub_le _ _).trans (by linarith only [b₁,b₂]))

end Detector

end
end MandelbrotArea.Periods.Surgery
