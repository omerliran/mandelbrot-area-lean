module

public import MandelbrotArea.SurgeryRootFloorPostcritical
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
# Mass near every point related to the critical orbit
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


open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {U V : Set ℂ} {q : ℕ}

public theorem Light.backward (s : InfiniteReturns c) (h : Light c (quad c x)) :
    Light c x := by
  intro ε e
  obtain ⟨R,p,H⟩ := h (min (ε/8) (1/2)) (by positivity)
  have t : Continuous (quad c) := cont_point c 1
  obtain ⟨r,v,K⟩ := Metric.continuousAt_iff.mp (t.continuousAt (x:=x)) R p
  refine ⟨r/2,half_pos v,?_⟩
  filter_upwards [H,(tendsto_add_atTop_nat 1).eventually H] with n g G I u
  let J := I.image Nat.succ
  have a (i) (l : i ∈ I) : dist (critical (i+1) c) (quad c x) ≤ R :=
    (K ((u i l).2.trans_lt (half_lt_self v))).le
  have b : (∑ i ∈ I, ‖dyn c i‖⁻¹) ≤ 4*∑ j ∈ J, ‖dyn c j‖⁻¹ := by
    unfold J
    rw [Finset.sum_image (Nat.succ_injective.injOn),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i l
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (norm_pos_iff.mpr (s.nonzero _))
      (norm_pos_iff.mpr (s.nonzero _)),one_mul,Rescaling.critical_step]
    exact mul_le_mul_of_nonneg_right (by linarith only [critical_bound s.exceptional_mem.1 i])
      (norm_nonneg _)
  apply b.trans
  by_cases m : n ∈ I
  · have d := G J (by
      intro j l
      obtain ⟨i,w,rfl⟩ := Finset.mem_image.mp l
      exact ⟨Nat.succ_le_succ (u i w).1,a i w⟩)
    have y : ‖dyn c (n+1)‖⁻¹ ≤ ∑ j ∈ J, ‖dyn c j‖⁻¹ :=
      Finset.single_le_sum (f:=fun j ↦ ‖dyn c j‖⁻¹)
        (fun j _ ↦ by positivity) (Finset.mem_image_of_mem Nat.succ m)
    have z := d.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (weights_pos _ _).le)
    have w : weights c (n+1) ≤ 2*weights c n := by
      linarith only [y,z,weights_step c n]
    have A := d.trans (mul_le_mul (min_le_left _ _) w (weights_pos _ _).le (by positivity))
    linarith only [A]
  have d := g J (by
    intro j l
    obtain ⟨i,w,rfl⟩ := Finset.mem_image.mp l
    have f : i ≠ n := by rintro rfl; exact m w
    exact ⟨lt_of_le_of_ne (u i w).1 f,a i w⟩)
  have A := d.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (weights_pos _ _).le)
  linarith only [A,mul_pos e (weights_pos c n)]

public lemma Light.pull (s : InfiniteReturns c) (j : ℕ)
    (h : Light c ((quad c)^[j] x)) : Light c x := by
  induction j generalizing x with
  | zero => exact h
  | succ j ih => exact Light.backward s (ih h)

/-- Any point whose forward orbit meets the critical orbit
has vanishing relative mass in shrinking neighborhoods. -/
public theorem orbit_relation (s : InfiniteReturns c)
    (h : (quad c)^[i] x = (quad c)^[j] 0) : Light c x := by
  apply Light.pull s (i+1)
  rw [iterate_succ_apply',h,← iterate_succ_apply' (quad c) j 0,iterate_succ_apply,
    show quad c 0 = c by simp [quad],← critical_eq]
  exact postcritical s j

end
end MandelbrotArea.Periods.Surgery.RootFloor
