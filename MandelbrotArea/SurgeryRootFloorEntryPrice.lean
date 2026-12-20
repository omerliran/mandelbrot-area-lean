module

public import MandelbrotArea.SurgeryRootFloorEntryMass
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
# Visit counts from the center distance at the first entry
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


open FlightWindow FlightPressure.Chart.Plane.Exchange.Duration.Duo
open FlightPressure.Chart.Plane.Punctured
variable {ν α : ℝ} {h l q : ℕ}

open RigidReturn
open FlightPressure.Chart.Plane (scale_dist)
open Moment (visits)

open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator

/-- No upper bound on final mass or lower bound on any derivative is
required. The constant multiplying the center distance is independent
of the size T of the observation disk. -/
public theorem entry_price (b : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 ≤ T →
    ∃ A : ℝ, T ≤ A ∧ ∀ {c : ℂ} {k h : ℕ}, InfiniteReturns c →
      Shielded c k B → h ≤ k → (∀ j < h, A*‖critical k c‖ < ‖critical j c‖) →
      ∀ I : Finset ℕ, (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖) →
      (∑ i ∈ I, ‖dyn c (i+1)‖⁻¹)*‖critical k c‖^2 ≤
        C*weights c k*proximity c h := by
  obtain ⟨D,d,G⟩ := weight_compare
  have P := one_pos.trans_le d
  have H := one_pos.trans_le b
  refine ⟨32068*B*D,by positivity,?_⟩
  intro T t
  obtain ⟨A,a,F⟩ := entry_mass b t
  refine ⟨A,a,?_⟩
  intro c k h s w l Z I e
  have Y := F s w l Z I e
  obtain ⟨z,⟨i,u,x⟩,Q⟩ := G s.exceptional_mem.2 h
  have U := (w _ (u.trans l) z x).trans (mul_le_mul_of_nonneg_left Q H.le)
  have p : 0 ≤ ∑ i ∈ I, ‖dyn c (i+1)‖⁻¹ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have v := proximity_pos s.exceptional_mem.2 h
  linarith only [mul_le_mul_of_nonneg_left U p,mul_le_mul_of_nonneg_right Y
    (show 0 ≤ B*D*proximity c h by positivity)]

public theorem entry_count (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < L) :
    ∃ A θ : ℝ, ∃ N : ℕ, T ≤ A ∧ 0 < θ ∧
    ∀ {c : ℂ} {k h : ℕ}, InfiniteReturns c → Shielded c k B → h ≤ k →
      (∀ j < h, A*‖critical k c‖ < ‖critical j c‖) →
      weights c k*proximity c h ≤ L*‖critical k c‖^2 →
      ∀ I : Finset ℕ, (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖) →
      I.card ≤ N ∧ ∀ i ∈ I, θ ≤ ‖dyn c (i+1)‖ := by
  obtain ⟨C,u,G⟩ := entry_price b
  obtain ⟨A,a,F⟩ := G t
  let θ := (C*L)⁻¹
  have f : 0 < θ := by unfold θ; positivity
  obtain ⟨N,Y⟩ := Sweep.count b t f
  refine ⟨A,θ,N,a,f,?_⟩
  intro c k h s w l V d I H
  have U (i) (z : i ∈ I) : θ ≤ ‖dyn c (i+1)‖ := by
    have M := F s w l V {i} (fun j g ↦ (Finset.mem_singleton.mp g).symm ▸ H i z)
    rw [Finset.sum_singleton] at M
    have P := norm_pos_iff.mpr (s.no_center k)
    have D : ‖dyn c (i+1)‖⁻¹ ≤ C*L := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos P)
      linarith only [M,mul_le_mul_of_nonneg_left d u.le]
    exact (inv_le_inv₀ (by positivity : 0 < C*L)
      (inv_pos.mpr (norm_pos_iff.mpr (s.nonzero (i+1))))).mpr D |>.trans_eq (inv_inv _)
  exact ⟨Y s w (fun i z ↦ ⟨(H i z).1,(H i z).2,U _ z⟩),U⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
