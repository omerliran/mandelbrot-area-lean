module

public import MandelbrotArea.SurgeryRootFloorClusterGap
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
# Propagating a gap beyond the first close zero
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

/-- A first branch in the prefix, together with clustering up to a
possibly much later time, gives a gap for the entire remaining part. -/
public theorem branch_window (s : InfiniteReturns c) (b : 1 ≤ B) (a : 1 ≤ C)
    (t : 64*(K+1) ≤ T) (g : 1 ≤ K) (w : Shielded c k B)
    (u : m+1+n = h) (l : h ≤ k)
    (F : Rescaling.Branch c q m T (T*(2*C*‖critical k c‖^2)))
    (H : ∀ {i j : ℕ} {x y : ℂ}, i < h → j < h →
      (quad c)^[i] x = 0 → (quad c)^[j] y = 0 →
      dist x c ≤ T*C*‖critical k c‖^2 → dist y c ≤ T*C*‖critical k c‖^2 →
      dist x y < 1/(16*K*B)*‖critical k c‖^2) :
    GapAt c n (K^2) (dist ((quad c)^[m+1] c) c) := by
  let r := ‖critical k c‖
  let R := T*C*r^2
  have p : 0 < r := norm_pos_iff.mpr (s.no_center k)
  have y₀ := one_pos.trans_le a
  have x₀ := one_pos.trans_le b
  have z₀ := one_pos.trans_le g
  have v : 64 ≤ T := by linarith only [t,g]
  have X : 0 < T := by linarith only [v]
  have Y : 0 < R := by unfold R; positivity
  have D := norm_pos_iff.mpr (s.nonzero m)
  obtain ⟨y,e,Z⟩ := F.zero
  have A : dist y c ≤ R := by
    have O : T*(2*C*‖critical k c‖^2) = 2*R := by unfold R r;ring
    linarith only [Z,O,Y,mul_le_mul_of_nonneg_right v (dist_nonneg (x:=y) (y:=c))]
  have I : InjOn ((quad c)^[m]) (ball c (64*R)) := by
    apply F.univalent.mono
    apply ball_subset_ball
    change 64*R ≤ T*(T*(2*C*r^2))
    rw [show T*(2*C*r^2)=2*R by unfold R;ring]
    linarith only [mul_le_mul_of_nonneg_right v Y.le,Y]
  have P : ‖critical m c‖ ≤ 4*C*r^2*‖dyn c m‖ := by
    apply le_of_mul_le_mul_left _ X
    unfold r
    linarith only [F.offset]
  have J : 4*(K+1)*‖critical m c‖ < R*‖dyn c m‖ := by
    unfold R
    linarith only [mul_le_mul_of_nonneg_left P (show 0 ≤ K+1 by positivity),
      mul_le_mul_of_nonneg_right t (show 0 ≤ C*r^2*‖dyn c m‖ by positivity),
      show 0 < (K+1)*C*r^2*‖dyn c m‖ by positivity]
  apply cluster_gap s Y I e A g J u
  intro i L x W V
  have N := H L (by omega : m < h) W e V A
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity : 0 < 16*K*B)] at N
  apply lt_of_mul_lt_mul_left _ x₀.le
  linarith only [N,w m (by omega) y e]

end
end MandelbrotArea.Periods.Surgery.RootFloor
