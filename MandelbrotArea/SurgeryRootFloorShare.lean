module

public import MandelbrotArea.SurgeryRootFloorLastVisit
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Vanishing relative mass near the critical value
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn
variable {ε T S K : ℝ}

open ReturnJet.Reciprocal.Translation
variable {η θ : ℝ}

/-- The total reciprocal mass immediately after all sufficiently
small visits is a vanishing fraction of the full mass, uniformly
over the cutoff. The denominator need not include the last step. -/
public theorem small_share (s : InfiniteReturns c) (e : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ) (I : Finset ℕ),
      (∀ i ∈ I, i ≤ n ∧ ‖critical i c‖ ≤ r) →
      (∑ i ∈ I, ‖dyn c (i+1)‖⁻¹) ≤ ε*weights c n := by
  obtain ⟨R,p,H⟩ := long_sample s (16034/ε)
  refine ⟨R/1002,by positivity,?_⟩
  intro n I a
  rcases I.eq_empty_or_nonempty with rfl|w
  · rw [Finset.sum_empty]
    exact (mul_pos e (weights_pos _ _)).le
  let j := I.max' w
  have l : j ∈ I := I.max'_mem w
  have G (i) (t : i ∈ I) : 1002*‖critical i c‖ ≤ R := by
    linarith only [(le_div_iff₀ (by norm_num : (0:ℝ) < 1002)).mp (a i t).2]
  have V : ‖critical j c‖ ≤ R := by linarith only [G j l,norm_nonneg (critical j c)]
  obtain ⟨m,_,U,Q⟩ := H V
  have J := Q.complete s.exceptional_mem.2 (G _ l) (I:=I)
    (fun i t ↦ ⟨Finset.le_max' _ _ t,G _ t⟩)
  apply le_of_mul_le_mul_right _ (weights_pos c m)
  have D := (div_le_iff₀ e).mp U
  linarith only [J,mul_le_mul_of_nonneg_right D (weights_pos c n).le,
    mul_le_mul_of_nonneg_left (weights_mono c (a j l).1) (show (0:ℝ) ≤ 16034 by norm_num)]

public theorem near_value (s : InfiniteReturns c) (e : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ I : Finset ℕ,
      (∀ i ∈ I, i ≤ n ∧ dist (critical i c) c ≤ r) →
      (∑ i ∈ I, ‖dyn c i‖⁻¹) ≤ ε*weights c n := by
  obtain ⟨R,p,H⟩ := small_share s (half_pos e)
  refine ⟨R^2,sq_pos_of_pos p,?_⟩
  filter_upwards [(divergent s).eventually (eventually_ge_atTop (2/ε))] with n d I u
  let J := (I.erase 0).image Nat.pred
  have P (j) (h : j ∈ J) : j ≤ n ∧ ‖critical j c‖ ≤ R := by
    obtain ⟨i,l,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨t,a⟩ := Finset.mem_erase.mp l
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t
    obtain ⟨b,G⟩ := u _ a
    change dist (critical j c^2+c) c ≤ R^2 at G
    rw [dist_eq_norm,add_sub_cancel_right,norm_pow] at G
    exact ⟨Nat.le_of_succ_le b,le_of_sq_le_sq G p.le⟩
  have X := H n J P
  have M : (∑ i ∈ I.erase 0, ‖dyn c i‖⁻¹) ≤ ε/2*weights c n := by
    apply le_trans (le_of_eq ?_) X
    have F : InjOn Nat.pred (I.erase 0 : Set ℕ) := by
      intro x h y g l
      have r := (Finset.mem_erase.mp h).1
      have t := (Finset.mem_erase.mp g).1
      rw [Nat.pred_eq_sub_one,Nat.pred_eq_sub_one] at l
      omega
    unfold J
    rw [Finset.sum_image F]
    apply Finset.sum_congr rfl
    intro i h
    rw [Nat.pred_eq_sub_one,Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finset.mem_erase.mp h).1)]
  rw [div_le_iff₀ e] at d
  by_cases v : 0 ∈ I
  · rw [← Finset.sum_erase_add _ _ v,show dyn c 0 = 1 from rfl,norm_one,inv_one]
    linarith only [M,d]
  rw [Finset.erase_eq_of_notMem v] at M
  linarith only [M,d]

end
end MandelbrotArea.Periods.Surgery.RootFloor
