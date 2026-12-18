module

public import MandelbrotArea.PerturbCollision
public import MandelbrotArea.UniformOmissions
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform relative distortion of three critical orbit points
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

namespace Atlas
variable (A : Atlas T)

@[expose] public def distortionBound (r K : ℝ) :=
  Renorm.Visits.Punctures.cost (2*r/(1-r)) K

public lemma bound_one (r : ℝ) (d : 1 ≤ K) : 1 ≤ distortionBound r K :=
  cost_one d _

public lemma bound_pos (r : ℝ) (d : 1 ≤ K) : 0 < distortionBound r K :=
  zero_lt_one.trans_le (bound_one r d)

public lemma equal_transfer (h : x ∈ closure attracting)
    (l : ‖a‖ < 1) (m : ‖b‖ < 1) (i j : ℕ) :
    A.post x i a = A.post x j a ↔ A.post x i b = A.post x j b := by
  rw [A.post_eq_iff l h,A.post_eq_iff m h]

public theorem relative (h : x ∈ closure attracting) (l : r < 1) (u : ‖a‖ ≤ r) (v : ‖b‖ ≤ r)
    (d : 1 ≤ K) {i j k : ℕ}
    (t : dist (A.post x i a) (A.post x j a) ≤ K * dist (A.post x k a) (A.post x j a)) :
    dist (A.post x i b) (A.post x j b) ≤
      distortionBound r K * dist (A.post x k b) (A.post x j b) := by
  have q := A.equal_transfer h (u.trans_lt l) (v.trans_lt l)
  by_cases c : A.post x i a = A.post x j a
  · rw [(q i j).mp c,dist_self]
    exact mul_nonneg (bound_pos r d).le dist_nonneg
  by_cases m : A.post x i a = A.post x k a
  · rw [(q i k).mp m]
    exact le_mul_of_one_le_left dist_nonneg (bound_one r d)
  have n : A.post x k a ≠ A.post x j a := by
    intro y;rw [y,dist_self,mul_zero] at t;exact (dist_pos.mpr c).not_ge t
  let f := fun z ↦ (A.post x i z - A.post x j z)/(A.post x k z - A.post x j z)
  have s (z) (p : z ∈ ball (0:ℂ) 1) : A.post x k z - A.post x j z ≠ 0 :=
    sub_ne_zero.mpr (mt (A.equal_transfer h (u.trans_lt l) (mem_ball_zero_iff.mp p) k j).mpr n)
  have w : Omits f 0 1 := by
    refine ⟨fun z p ↦ ((A.post_analytic h i z p).sub (A.post_analytic h j z p)).div
      ((A.post_analytic h k z p).sub (A.post_analytic h j z p)) (s z p),?_,?_⟩
    · intro z p
      exact div_ne_zero (sub_ne_zero.mpr (mt
        (A.equal_transfer h (u.trans_lt l) (mem_ball_zero_iff.mp p) i j).mpr c)) (s z p)
    intro z p g
    exact m ((A.equal_transfer h (u.trans_lt l) (mem_ball_zero_iff.mp p) i k).mpr
      (sub_left_inj.mp ((div_eq_one_iff_eq (s z p)).mp g)))
  have core : Core 0 1 r (1-r) (2*r/(1-r)) := by
    refine ⟨sub_pos.mpr l,by linarith,?_⟩
    rw [mul_div_cancel₀ _ (sub_pos.mpr l).ne']
  have y : ‖f a‖ ≤ K := by
    unfold f
    rw [norm_div,← dist_eq_norm,← dist_eq_norm]
    exact (div_le_iff₀ (dist_pos.mpr n)).mpr t
  have p := core.apply (mem_closedBall_zero_iff.mpr u) (mem_closedBall_zero_iff.mpr v) w d y
  unfold f at p
  rw [norm_div,← dist_eq_norm,← dist_eq_norm] at p
  exact (div_le_iff₀ (dist_pos.mpr (mt (q k j).mpr n))).mp p

end Atlas

end
end MandelbrotArea.Periods.Perturbation
