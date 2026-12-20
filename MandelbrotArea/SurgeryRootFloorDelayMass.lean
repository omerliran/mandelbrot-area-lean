module

public import MandelbrotArea.SurgeryRootFloorGapCost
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
# Negligible mass between a nearby preimage and a return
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

open Ramified.Landing.FullPull.Gap.RootRing
open Rescaling
open scoped Real

/-- If a nearby preimage occurs well before the first return to an
enlarged disk, the intervening steps carry arbitrarily little of
the absolute reciprocal mass. The first return step is included. -/
public theorem delay_mass (b : 1 ≤ B) (a : 1 ≤ C) (e : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ} {k h i : ℕ}, InfiniteReturns c →
      Shielded c k B → i < h → h ≤ k →
      (∀ j < h, A*‖critical k c‖ < ‖critical j c‖) →
      (∃ z ∈ zeros c i, dist z c ≤ C*‖critical k c‖^2) →
      weights c h-weights c i ≤ ε*weights c h := by
  obtain ⟨K,T,g,t,F⟩ := gap_cost e
  have y : 32 ≤ T := by linarith only [t,g]
  have Y : 1 ≤ T := by linarith only [y]
  have b₀ := one_pos.trans_le b
  have g₀ := one_pos.trans_le g
  have C₀ := one_pos.trans_le a
  obtain ⟨L,v,U⟩ := early_branch b a y
  obtain ⟨D,p,V⟩ := early_cluster b (one_le_mul_of_one_le_of_one_le Y a)
    (show 0 < 1/(16*K*B) by positivity)
  let A := max L (max D (4*C*T))
  have j : 1 ≤ A := v.trans (le_max_left ..)
  refine ⟨A,j,?_⟩
  rintro c k h i s f u l Q ⟨z,⟨q,w,W⟩,d⟩
  have P := norm_pos_iff.mpr (s.no_center k)
  have shrink {M : ℝ} (v : M ≤ A) (x : ℕ) (e : x < h) :
      M*‖critical k c‖ < ‖critical x c‖ :=
    (mul_le_mul_of_nonneg_right v P.le).trans_lt (Q x e)
  obtain ⟨m,o,H⟩ := U s f (show i+1 ≤ k by omega)
    (fun x z ↦ shrink (le_max_left ..) _ (by omega))
    ⟨q,Nat.lt_succ_of_le w,z,W,d⟩
  obtain ⟨n,N⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ h by omega)
  have G := branch_window s b a t g f N.symm l H (V s f l
    (shrink ((le_max_left ..).trans (le_max_right ..))))
  have X := shrink (show 4*C*T ≤ A from (le_max_right ..).trans (le_max_right ..))
    m (by omega)
  have D₀ : T < ‖critical k c‖*‖dyn c m‖ := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*C*T*‖critical k c‖ by
      have := one_pos.trans_le Y
      positivity)
    linarith only [H.offset,mul_lt_mul_of_pos_left X (one_pos.trans_le Y)]
  have M : T < ‖dyn c (m+1)‖ := by
    rw [critical_step]
    have O : ‖critical k c‖ ≤ ‖critical m c‖ :=
      (le_mul_of_one_le_left P.le j).trans (Q _ (by omega)).le
    exact D₀.trans_le (mul_le_mul_of_nonneg_right
      (by linarith only [O,P]) (norm_nonneg _))
  exact (sub_le_sub_left (weights_mono c (by omega : m ≤ i)) _).trans (F s N.symm M G)

end
end MandelbrotArea.Periods.Surgery.RootFloor
