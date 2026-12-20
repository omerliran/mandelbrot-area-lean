module

public import MandelbrotArea.SurgeryRootFloorAfterClear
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
# A separated strong entry on each enlarged return scale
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

/-- The first entry at a radius chosen in a factor-two interval
has a fixed gap in modulus from every predecessor. -/
public theorem first_entry (b : 1 ≤ B) (a : 1 ≤ A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℂ} {k : ℕ}, InfiniteReturns c → Shielded c k B →
      ∃ h ≤ k, ‖critical h c‖ ≤ 2*A*‖critical k c‖ ∧
        (∀ i < h, A*‖critical k c‖ < ‖critical i c‖) ∧
        ∀ i < h, ‖critical h c‖ + δ*‖critical k c‖ ≤ ‖critical i c‖ := by
  obtain ⟨δ,d,H⟩ := Sweep.hole b le_rfl (one_pos.trans_le a)
  refine ⟨δ,d,?_⟩
  intro c k s f
  have q := norm_pos_iff.mpr (s.no_center k)
  obtain ⟨r,⟨l,u⟩,G⟩ := H s f (show ‖(0:ℂ)‖ ≤ 1*‖critical k c‖ by simp)
  have t : ‖critical k c‖ ≤ r :=
    (le_mul_of_one_le_left q.le a).trans l
  have e : ∃ i, ‖critical i c‖ ≤ r := ⟨k,t⟩
  let h := Nat.find e
  have P : h ≤ k := Nat.find_min' e t
  have F : ‖critical h c‖ ≤ r := Nat.find_spec e
  have L (i) (w : i < h) : r < ‖critical i c‖ := lt_of_not_ge (Nat.find_min e w)
  refine ⟨h,P,F.trans u,fun i w ↦ l.trans_lt (L i w),?_⟩
  intro i w
  have V := G i (w.le.trans P)
  rw [dist_zero_right,abs_of_pos (sub_pos.mpr (L i w))] at V
  linarith only [V,F]

public theorem entry_floor (b : 1 ≤ B) (a : 1 ≤ A) (d : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c : ℂ} {k h : ℕ}, InfiniteReturns c → Shielded c k B →
      h ≤ k → ‖critical h c‖ ≤ A*‖critical k c‖ →
      (∀ i < h, ‖critical h c‖ + δ*‖critical k c‖ ≤ ‖critical i c‖) →
      η ≤ ‖dyn c (h+1)‖ := by
  obtain ⟨R,η,J,r,_,g,H⟩ := first_floor b a d
  refine ⟨η,g,?_⟩
  intro c k h s f u v P
  have q := norm_pos_iff.mpr (s.no_center k)
  have D : ‖Moment.point c k h‖ ≤ A := by rw [Moment.point,norm_div,div_le_iff₀ q];exact v
  have Z (i) (l : i < h) : δ ≤ dist (Moment.point c k i) (Moment.point c k h) := by
    rw [Moment.point,Moment.point,scale_dist,le_div_iff₀ q,dist_eq_norm]
    linarith only [P i l,norm_sub_norm_le (critical i c) (critical h c)]
  exact (H s f u D Z).2 h (Moment.mem_visits.mpr ⟨u,by simpa only [dist_self] using r.le⟩)

end
end MandelbrotArea.Periods.Surgery.RootFloor
