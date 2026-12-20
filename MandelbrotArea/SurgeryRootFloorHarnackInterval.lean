module

public import MandelbrotArea.SurgeryRootFloorFreeDerivative
public import MandelbrotArea.SurgeryRootFloorDerivativePeak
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
# An interval estimate independent of derivative records
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {ε η T S K : ℝ} {f g F : ℂ → ℂ}


open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit
variable {G ρ : ℝ}


variable {W U V : ℝ}


open Rescaling Rescaling.Span Punctures.Preimages
open Rescaling.Growth
variable {ι : ℝ}


open Ramified.Landing.FullPull.Gap
open Punctures.Contacts
variable {Q : ℝ} {v : ℂ} {U₀ : ℕ → ℂ → ℂ}

variable {H b α β γ : ℝ}

variable {l q p : ℕ}

public lemma harnack_ratio (q : 1 < T) (o : 0 < d)
    (h : AnalyticOnNhd ℂ f (ball c (T*d))) (u : ∀ z ∈ ball c (T*d), f z ≠ 0)
    (a : ∀ z ∈ ball c (T*d), ‖f z‖ < A) (v : x ∈ closedBall c d)
    (b : ‖f c‖ ≤ ‖f x‖*S) :
    (T+1)*(-Real.log S) ≤ 2*(Real.log A-Real.log ‖f c‖) := by
  have e := one_pos.trans q
  have p := mul_pos e o
  have w : x ∈ closedBall c ((1/T)*(T*d)) := by
    rwa [← mul_assoc,one_div,inv_mul_cancel₀ e.ne',one_mul]
  have G := Terminal.harnack p (by positivity : 0 ≤ 1/T) ((div_lt_one e).mpr q) h u a w
  have X := norm_pos_iff.mpr (u c (mem_ball_self p))
  have Y := norm_pos_iff.mpr (u x
    (closedBall_subset_ball (lt_mul_of_one_lt_left o q) v))
  have P := pos_of_mul_pos_right (X.trans_le b) Y.le
  have L₀ := Real.log_le_log X b
  rw [Real.log_mul Y.ne' P.ne'] at L₀
  field_simp at G
  linarith only [G,mul_le_mul_of_nonneg_left L₀ (show 0 ≤ T+1 by positivity)]

public theorem free_interval (q : 1 < T) (p : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c z : ℂ} {m n : ℕ} {d : ℝ},
      c ∉ attracting → ‖dyn c (m+1)‖ ≤ 1 → 0 < d → m ≤ n →
      (quad c)^[n] z = 0 → dist z c ≤ d →
      (∀ i ≤ m, ∀ x, (quad c)^[i] x = 0 → (T+η)*d ≤ dist x c) →
      (T+1)*(-Real.log (d*expansion c m (n+1))) ≤
        2*(Real.log C - Real.log (d*‖dyn c m‖/‖critical m c‖)) := by
  obtain ⟨C,b,H⟩ := free_derivative q.le p
  refine ⟨C,b,?_⟩
  intro c z m n d s E o l Z y G
  obtain ⟨x,v,X⟩ := root_peak s l Z y
  have J := H s E o G
  have A := (iterate_entire c m).deriv.mono (subset_univ (ball c (T*d)))
  have M := harnack_ratio q o A (fun z w ↦ (J z w).1) (fun z w ↦ (J z w).2) v
    (S:=d*expansion c m (n+1)) (by rw [(state c c m).2.deriv];exact X)
  have r₀ := norm_pos_iff.mpr (LocalSize.no_zero s m)
  have v₀ := norm_pos_iff.mpr (no_short_of_out s m).nonzero
  have a := one_pos.trans_le b
  rw [(state c c m).2.deriv,Real.log_div (by positivity) o.ne',Real.log_mul a.ne' r₀.ne'] at M
  rw [Real.log_div (by positivity) r₀.ne',Real.log_mul o.ne' v₀.ne']
  unfold dyn at *
  exact M.trans_eq (by ring)

end
end MandelbrotArea.Periods.Surgery.RootFloor
