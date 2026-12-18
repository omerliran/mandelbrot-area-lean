module

public import MandelbrotArea.PerturbPhysical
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
# Deep returns with bounded derivative and confined multiples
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

public structure Deep (x : ℂ) (n : ℕ) (K R : ℝ) : Prop where
  lower : 1 ≤ K
  first : 0 < n
  pos : 0 < ‖(quad x)^[n+1] 0‖
  earlier : ∀ i : ℕ, 0 < i → i ≤ n → R*‖(quad x)^[n+1] 0‖ < ‖(quad x)^[i] 0‖
  multiples : ∀ i : ℕ, ‖(quad x)^[(n+1)*i] 0‖ ≤ K * ‖(quad x)^[n+1] 0‖
  derivative : ‖(quad x)^[n+1] 0‖ * ‖dyn x n‖ ≤ K

@[expose] public def ArbitrarilyDeep (x : ℂ) :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ R : ℝ, 1 ≤ R → ∃ᶠ n : ℕ in atTop, Deep x n K R

namespace Atlas
variable (A : Atlas T)

public theorem post_relative (h : x ∈ closure attracting) (l : r < 1)
    (u : ‖a‖ ≤ r) (v : ‖b‖ ≤ r) (d : 1 ≤ K)
    (t : ‖A.post x i a‖ ≤ K*‖A.post x k a‖) :
    ‖A.post x i b‖ ≤ distortionBound r K * ‖A.post x k b‖ := by
  simpa only [post_zero,dist_zero_right] using A.relative h l u v d (i:=i) (k:=k)
    (j:=0) (by rw [post_zero,dist_zero_right,dist_zero_right];exact t)

public lemma post_multiples (h : x ∈ closure attracting) (l : r < 1)
    (v : ‖e‖ ≤ r) (t : Deep x n K R) (i : ℕ) :
    ‖A.post x ((n+1)*i) e‖ ≤ distortionBound r K * ‖A.post x (n+1) e‖ := by
  apply A.post_relative h l ((norm_zero (E:=ℂ)).le.trans ((norm_nonneg e).trans v)) v t.lower
  rw [A.post_start h,A.post_start h]
  exact t.multiples i

public lemma post_earlier (h : x ∈ closure attracting) (l : r < 1)
    (v : ‖e‖ ≤ r) (t : Deep x n K R) (p : 1 ≤ L) (m : distortionBound r L ≤ R)
    (b : 0 < i) (d : i ≤ n) : L*‖A.post x (n+1) e‖ < ‖A.post x i e‖ := by
  by_contra! w
  have y := A.post_relative h l v ((norm_zero (E:=ℂ)).le.trans ((norm_nonneg e).trans v)) p w
  rw [A.post_start h,A.post_start h] at y
  exact (t.earlier i b d).not_ge (y.trans (mul_le_mul_of_nonneg_right m t.pos.le))

public lemma post_pos (h : x ∈ closure attracting) (l : ‖e‖ < 1)
    (t : Deep x n K R) : 0 < ‖A.post x (n+1) e‖ := by
  apply norm_pos_iff.mpr
  intro q
  exact (norm_pos_iff.mp t.pos) ((A.post_eq_iff l h (n+1) 0).mp q)

@[expose] public def allowanceK (r K : ℝ) := max K (distortionBound r K)

public lemma allowance_lower (r : ℝ) (p : 1 ≤ K) : 1 ≤ allowanceK r K :=
  p.trans (le_max_left _ _)

public theorem post_strength (h : x ∈ closure attracting) (l : r < 1) (v : ‖e‖ ≤ r)
    (t : Deep x n K R) (m : distortionBound r (64*allowanceK r K) ≤ R) :
    A.strength x n e ≤ 4*allowanceK r K := by
  have d := allowance_lower r t.lower
  apply A.barrier h l v
  · intro z q
    exact ⟨d,t.first,A.post_pos h (q.trans_lt l) t,
      fun _ b u ↦ A.post_earlier h l q t (by linarith) m b u,
      (A.post_multiples h l q t 2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  rw [A.strength_start h]
  exact t.derivative.trans (by linarith only [d,show K ≤ allowanceK r K from le_max_left _ _])

end Atlas

end
end MandelbrotArea.Periods.Perturbation
