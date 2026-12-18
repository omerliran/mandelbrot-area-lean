module

public import MandelbrotArea.WeightedVisits
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial rates of recurrence and derivative growth

When (n+1)^α times the distance to zero is bounded on a subsequence,
derivatives at some strict records grow at least as fast as (j+1)^α.
The derivative one step later is uniformly separated from zero there.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

variable {w : ℕ → ℝ} {α : ℝ}

@[expose] public def pace (α : ℝ) (n : ℕ) : ℝ := ((n:ℝ)+1)^α

public theorem power_weight (p : 0 < α) : ∃ k, Weight (pace α) k := by
  obtain ⟨k,b⟩ := exists_nat_gt ((10:ℝ)^α⁻¹)
  have l : 0 < (k:ℝ) := lt_trans (by positivity) b
  have e : 10 ≤ (k:ℝ)^α := by
    have t := Real.rpow_le_rpow (by positivity) b.le p.le
    rwa [Real.rpow_inv_rpow (by norm_num) p.ne'] at t
  refine ⟨k,fun _ ↦ by unfold pace; positivity,fun i j v ↦ Real.rpow_le_rpow
    (by positivity) (by exact_mod_cast Nat.add_le_add_right v 1) p.le,
    by exact_mod_cast l,fun i j a ↦ ?_⟩
  unfold pace
  refine (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ ((i:ℝ)+1)^α)).trans ?_
  rw [mul_comm,← Real.mul_rpow (by positivity) l.le]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast a) p.le

public theorem pointwise (h : InfiniteReturns c) (u : Weight w k)
    (b : ∀ i, (∀ j < i, ‖critical i c‖ < ‖critical j c‖) → ‖dyn c i‖ ≤ L*w i) :
    ∀ n, 1 ≤ 32*k*L*(w n*‖critical n c‖) := by
  intro n
  obtain ⟨j,_,d,_,a,_⟩ := weighted h u n
  apply le_of_mul_le_mul_right _ (u.pos j)
  rw [one_mul]
  refine a.trans ?_
  have W := u.pos n
  linarith only [mul_le_mul_of_nonneg_left (b j d)
    (by positivity : 0 ≤ 32*(k:ℝ)*(w n*‖critical n c‖))]

public theorem frequent_bound (h : InfiniteReturns c) (u : Weight w k)
    (t : Tendsto w atTop atTop)
    (a : ∃ᶠ n in atTop, (w n)^2*‖critical n c‖ ≤ L) :
    ∃ᶠ j in atTop, (∀ i < j, ‖critical j c‖ < ‖critical i c‖) ∧
      (w j)^2 * ‖critical j c‖ < 2*L ∧
      (w j)^2 ≤ 32*k*L*‖dyn c j‖ ∧ 1 ≤ 16*k*‖dyn c (j+1)‖ := by
  apply frequently_atTop.mpr
  intro N
  have d : ∀ᶠ n in atTop, ∀ j < N, 2*L < w n*(w j*‖critical j c‖) := by
    apply (eventually_all_finite (finite_Iio N)).mpr
    intro j _
    have l := mul_pos (u.pos j) (norm_pos_iff.mpr (h.no_center j))
    filter_upwards [t.eventually (eventually_gt_atTop (2*L/(w j*‖critical j c‖)))]
      with n v using (div_lt_iff₀ l).mp v
  obtain ⟨n,v,b⟩ := (a.and_eventually d).exists
  obtain ⟨j,l,g,m,q,r⟩ := weighted h u n
  have y := mul_lt_mul_of_pos_left m (u.pos n)
  refine ⟨j,le_of_not_gt (fun f ↦ ?_),g,?_,?_,r⟩
  · linarith only [v,y,b j f]
  · have o := mul_le_mul_of_nonneg_right (u.mono l)
      (mul_nonneg (u.pos j).le (norm_nonneg (critical j c)))
    linarith only [o,y,v]
  · have o := mul_le_mul_of_nonneg_right v (show 0 ≤ 32*(k:ℝ)*‖dyn c j‖ by positivity)
    linarith only [o,mul_le_mul_of_nonneg_left q (u.pos n).le,
      mul_le_mul_of_nonneg_right (u.mono l) (u.pos j).le]

public theorem powers (h : InfiniteReturns c) (v : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → (∃ᶠ n in atTop, pace α n * ‖critical n c‖ ≤ L) →
      ∃ᶠ j in atTop, (∀ i < j, ‖critical j c‖ < ‖critical i c‖) ∧
        pace α j * ‖critical j c‖ < 2*L ∧ pace α j ≤ C*L*‖dyn c j‖ ∧
        1 ≤ C/2*‖dyn c (j+1)‖ := by
  obtain ⟨k,u⟩ := power_weight (half_pos v)
  have d := u.step
  have t : Tendsto (pace (α/2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos v)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have w (i : ℕ) : (pace (α/2) i)^2 = pace α i := by
    rw [sq,pace,← Real.rpow_add (by positivity),add_halves,pace]
  refine ⟨32*k,by positivity,fun L _ b ↦ ?_⟩
  have q := frequent_bound (L:=L) h u t (by simpa only [w] using b)
  simpa only [w,show 32*(k:ℝ)/2 = 16*k by ring] using q

end
end MandelbrotArea.Periods.Renorm.Visits
