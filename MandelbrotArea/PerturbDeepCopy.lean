module

public import MandelbrotArea.PerturbDeep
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
# Transfer of arbitrarily deep returns to a copy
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

namespace Model
variable (A : Model H T e)

open Atlas

public lemma actual_pos (h : x ∈ closure attracting)
    (t : Deep x n K R) : 0 < ‖(quad (A.transform x))^[period H*(n+1)] 0‖ := by
  have v := A.post_pos h A.radius t
  rw [A.post_val h,norm_mul] at v
  exact pos_of_mul_pos_right v (norm_nonneg _)

public lemma actual_earlier (h : x ∈ closure attracting)
    (t : Deep x n K R) (p : 1 ≤ L) (m : distortionBound ‖e‖ L ≤ R)
    (b : 0 < i) (d : i < period H*(n+1)) :
    L*‖(quad (A.transform x))^[period H*(n+1)] 0‖ < ‖(quad (A.transform x))^[i] 0‖ := by
  apply lt_of_mul_lt_mul_left _ (norm_nonneg (Shape.scale H (A.transform x)))
  rw [mul_left_comm,← norm_mul,← norm_mul,← A.post_val h]
  by_cases y : period H ∣ i
  · obtain ⟨j,rfl⟩ := y
    rw [← A.post_val h]
    exact A.post_earlier h A.radius le_rfl t p m (Nat.pos_of_mul_pos_left b)
      (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left d))
  exact (A.post_earlier h A.radius le_rfl t p m (i:=1) Nat.one_pos t.first).trans
    ((A.post_size h 1 A.radius).trans_lt ((by norm_num : (4:ℝ)<128).trans (A.missed h i y)))

public lemma actual_multiples (h : x ∈ closure attracting)
    (t : Deep x n K R) (i : ℕ) :
    ‖(quad (A.transform x))^[period H*(n+1)*i] 0‖ ≤
      allowanceK ‖e‖ K*‖(quad (A.transform x))^[period H*(n+1)] 0‖ := by
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (A.unit_scale h))
  rw [mul_left_comm _ (allowanceK _ _),← norm_mul,← norm_mul,mul_assoc (period H),
    ← A.post_val h,← A.post_val h]
  exact (A.post_multiples h A.radius le_rfl t i).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

public theorem deep_copy (h : x ∈ closure attracting) (t : Deep x n K R)
    (p : 1 ≤ L) (a : distortionBound ‖e‖ L ≤ R)
    (m : distortionBound ‖e‖ (64*allowanceK ‖e‖ K) ≤ R) (w : period H*(n+1) = j+1) :
    Deep (A.transform x) j (4*allowanceK ‖e‖ K) L := by
  have v := allowance_lower ‖e‖ t.lower
  have z := Nat.le_mul_of_pos_left (n+1) (period_pos H)
  have f := t.first
  refine ⟨by linarith,by omega,?_,?_,?_,?_⟩
  · rw [← w];exact A.actual_pos h t
  · intro i b d
    rw [← w]
    exact A.actual_earlier h t p a b (by omega)
  · intro i
    rw [← w]
    exact (A.actual_multiples h t i).trans (mul_le_mul_of_nonneg_right
      (by linarith only [v]) (norm_nonneg _))
  rw [← A.strength_end h w]
  exact A.post_strength h A.radius le_rfl t m

public theorem deep (h : x ∈ closure attracting) (t : ArbitrarilyDeep x) :
    ArbitrarilyDeep (A.transform x) := by
  obtain ⟨K,u,k⟩ := t
  have d := allowance_lower ‖e‖ u
  refine ⟨4*allowanceK ‖e‖ K,by linarith,fun L p ↦ frequently_atTop.mpr fun i ↦ ?_⟩
  let R := max (distortionBound ‖e‖ L) (distortionBound ‖e‖ (64*allowanceK ‖e‖ K))
  have y : 1 ≤ R := (bound_one _ p).trans (le_max_left _ _)
  obtain ⟨n,b,c⟩ := frequently_atTop.mp (k R y) i
  have g := Nat.le_mul_of_pos_left (n+1) (period_pos H)
  exact ⟨period H*(n+1)-1,by omega,A.deep_copy h c p (le_max_left _ _)
    (le_max_right _ _) (by omega)⟩

end Model

end
end MandelbrotArea.Periods.Perturbation
