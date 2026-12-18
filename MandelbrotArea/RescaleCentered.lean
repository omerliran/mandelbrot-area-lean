module

public import MandelbrotArea.RescaleStable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# A simultaneous logarithmic window centered at an exact terminal root
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

@[expose] public def margin (A : ℝ) := 32*bound^2*(4*A)

public lemma margin_le (a : 1 ≤ A) : 4*A ≤ margin A := by
  unfold margin
  exact le_mul_of_one_le_left (by positivity) (by
    linarith only [one_le_pow₀ bound_one (n:=2)])

public lemma margin_one (a : 1 ≤ A) : 1 ≤ margin A :=
  le_trans (by linarith only [a]) (margin_le a)

/-- The base point of the rescaling satisfies the terminal equation
itself, even though the last logarithm is taken one iterate earlier. -/
public theorem Spacing.centered (s : Spacing c n w ((margin A)^2) d) (a : 1 ≤ A)
    (k : 0 < ε) (p : 0 < R) (b : R ≤ A) (l : 3*R ≤ A*ε)
    (y0 : (quad c)^[n] y = 0) (v : dist y w = d) :
    ∃ v L, Window c n w v L R ε := by
  have o := s.pos
  have m := margin_one a
  obtain ⟨J,u,j,g,z,f⟩ := s.maximum m (le_refl (margin A)) (by linarith only [a]) y0 v
  let v' := (J:ℂ)⁻¹
  have nrm : ‖v'‖ = J⁻¹ := by
    unfold v'
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos u]
  have hit {x} (r : x ∈ ball (0:ℂ) A) : w+v'*x ∈ ball w (4*A*d) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,nrm,inv_mul_lt_iff₀ u]
    linarith only [mem_ball_zero_iff.mp r,
      mul_lt_mul_of_pos_right j (zero_lt_one.trans_le a)]
  have t : ball w (4*A*d) ⊆ ball w (4*((margin A)^2*d)) := by
    apply ball_subset_ball
    have h : 4*A ≤ (margin A)^2 := (margin_le a).trans (by nlinarith only [m])
    linarith only [mul_le_mul_of_nonneg_right h o.le,mul_nonneg (sq_nonneg (margin A)) o.le]
  refine ⟨v',open_window p b k l (norm_pos_iff.mp (by rw [nrm]; positivity)) ?_ ?_ ?_ ?_⟩
  · exact fun i k _ h ↦ s.free i k _ (t (hit h))
  · intro i k x r
    rw [nrm,inv_mul_le_iff₀ u,mul_comm J]
    exact f i k _ (hit r)
  · intro i k
    rw [nrm,inv_mul_le_iff₀ u,mul_one]
    exact g i k
  obtain ⟨i,t,j⟩ := z
  exact ⟨i,t,by rw [nrm,j,inv_mul_cancel₀ u.ne']⟩

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
