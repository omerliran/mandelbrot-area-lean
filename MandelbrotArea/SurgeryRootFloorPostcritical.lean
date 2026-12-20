module

public import MandelbrotArea.SurgeryRootFloorUniqueTail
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
# Relative mass near every postcritical orbit point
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

/-- Reciprocal derivative sums have arbitrarily small relative
mass on some fixed neighborhood, for all long orbit segments. -/
@[expose] public def Light (c x : ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ I : Finset ℕ,
    (∀ i ∈ I, i ≤ n ∧ dist (critical i c) x ≤ r) →
    (∑ i ∈ I, ‖dyn c i‖⁻¹) ≤ ε*weights c n

public theorem Light.forward (s : InfiniteReturns c) (h : Light c x)
    (u : ∀ y ∈ orbitSet c, quad c x = quad c y → x = y) :
    Light c (quad c x) := by
  by_cases z : x = 0
  · rw [z,show quad c 0 = c by simp [quad]]
    exact fun _ e ↦ near_value s e
  intro ε eε
  have p := norm_pos_iff.mpr z
  obtain ⟨R,w,K⟩ := h (ε*‖x‖) (by positivity)
  let G := ball x (min R (‖x‖/2))
  let Y := quad c '' (orbitSet c ∩ Gᶜ) ∪ {c}
  have d : IsClosed Y := by
    have l : Continuous (quad c) := cont_point c 1
    exact (((orbitSet_compact s).inter_right isOpen_ball.isClosed_compl).image l).isClosed.union
      isClosed_singleton
  have a : quad c x ∈ Yᶜ := by
    rintro (⟨y,⟨b,f⟩,e⟩|e)
    · rw [← u y b e.symm] at f
      exact f (mem_ball_self (by positivity : 0 < min R (‖x‖/2)))
    · change x^2+c = c at e
      exact (pow_ne_zero 2 z) (add_eq_right.mp e)
  obtain ⟨r,b,m⟩ := isOpen_iff.mp d.isOpen_compl _ a
  refine ⟨r/2,half_pos b,?_⟩
  filter_upwards [K] with n f I H
  have v (i) (t : i ∈ I) : critical i c ∉ Y :=
    m (mem_ball.mpr ((H _ t).2.trans_lt (half_lt_self b)))
  have step (i) (t : i ∈ I) : i.pred+1=i := by
    cases i with
    | zero => exact False.elim (v _ t (Or.inr rfl))
    | succ i => rfl
  have J (i) (t : i ∈ I) : dist (critical i.pred c) x < min R (‖x‖/2) := by
    by_contra e
    exact v i t (Or.inl ⟨_,⟨critical_in_orbit c i.pred,e⟩,
      show critical (i.pred+1) c = critical i c by rw [step i t]⟩)
  have F : InjOn Nat.pred (I : Set ℕ) := by
    intro i h j l e
    exact (step i h).symm.trans ((congrArg (·+1) e).trans (step j l))
  have T := f (I.image Nat.pred) (by
    intro j t
    obtain ⟨i,l,rfl⟩ := Finset.mem_image.mp t
    exact ⟨Nat.le_trans (Nat.pred_le i) (H i l).1,(lt_min_iff.mp (J i l)).1.le⟩)
  rw [Finset.sum_image F] at T
  apply le_of_mul_le_mul_left _ p
  rw [Finset.mul_sum,show ‖x‖*(ε*weights c n)=ε*‖x‖*weights c n by ring]
  apply le_trans _ T
  apply Finset.sum_le_sum
  intro i t
  let y := critical i.pred c
  have L : ‖x‖ ≤ 2*‖y‖ := by
    have B := (lt_min_iff.mp (J i t)).2
    rw [dist_comm,dist_eq_norm] at B
    unfold y
    linarith only [B,norm_sub_norm_le x (critical i.pred c)]
  have M : ‖dyn c i‖ = 2*‖y‖*‖dyn c i.pred‖ := by
    simpa only [step i t] using (show ‖dyn c (i.pred+1)‖ = 2*‖y‖*‖dyn c i.pred‖ by
      rw [dyn_succ,norm_mul,norm_mul,Complex.norm_ofNat])
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (norm_pos_iff.mpr (s.nonzero _))
    (norm_pos_iff.mpr (s.nonzero _)),one_mul,M]
  exact mul_le_mul_of_nonneg_right L (norm_nonneg _)

public theorem postcritical (s : InfiniteReturns c) (i : ℕ) :
    Light c (critical i c) := by
  induction i with
  | zero => exact fun _ e ↦ near_value s e
  | succ i ih => exact Light.forward s ih (fun _ ↦ unique_next s i)

end
end MandelbrotArea.Periods.Surgery.RootFloor
