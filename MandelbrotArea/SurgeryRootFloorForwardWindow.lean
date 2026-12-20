module

public import MandelbrotArea.SurgeryRootFloorForwardDeficit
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
# Any time interval containing a cumulative drop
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

/-- Use any root at any time up to n. No nearest point or
strict drop at the last iterate is required. -/
public theorem forward_window :
    ∃ B C : ℝ, 1 ≤ B ∧ 1 ≤ C ∧ ∀ {c y : ℂ} {m n : ℕ} {d T : ℝ},
      c ∉ attracting → 0 < d → 1 < T → y ∈ zeros c n → dist y c ≤ d →
      (∀ i < m, ∀ x, (quad c)^[i] x = 0 → 4*T*d ≤ dist x c) →
      B*forward c m n < 1 →
      (T+1)*(-Real.log (B*forward c m n)) ≤
        2*Real.log (C*‖critical m c‖/(T*d*‖dyn c m‖)) := by
  obtain ⟨B,C,b,a,H⟩ := forward_deficit
  refine ⟨B,C,b,a,?_⟩
  intro c y m n d T s o t Y L₀ G M
  have f := zeros_finite c n
  obtain ⟨z,Z,U₀⟩ := f.toFinset.exists_min_image (fun z ↦ dist z c)
    ⟨y,f.mem_toFinset.mpr Y⟩
  have U (x) (X : x ∈ zeros c n) : dist z c ≤ dist x c := U₀ x (f.mem_toFinset.mpr X)
  obtain ⟨j,l,F⟩ := f.mem_toFinset.mp Z
  have p : 0 < dist z c := dist_pos.mpr fun w ↦ by
    rw [w,← critical_eq] at F
    exact LocalSize.no_zero s j F
  have q := (U _ Y).trans L₀
  have l₀ : m ≤ j := le_of_not_gt fun w ↦ by
    linarith only [G j w z F,q,mul_lt_mul_of_pos_right t o,o]
  let A := T*d/dist z c
  have r := one_pos.trans t
  have e : T ≤ A := (le_div_iff₀ p).mpr (mul_le_mul_of_nonneg_left q r.le)
  have J : A*dist z c = T*d := div_mul_cancel₀ _ p.ne'
  have b₀ := one_pos.trans_le b
  have a₀ := one_pos.trans_le a
  have P := mul_le_mul_of_nonneg_left (forward_mono c m l) b₀.le
  have N := H s p (t.trans_le e) l₀ F le_rfl
    (fun _ ⟨i,I,X⟩ ↦ U _ ⟨_,I.trans l,X⟩)
    (fun i I x X ↦ by rw [mul_assoc,J,← mul_assoc];exact G i I x X) (P.trans_lt M)
  rw [J] at N
  have R₀ := norm_pos_iff.mpr (LocalSize.no_zero s m)
  have S₀ := norm_pos_iff.mpr (no_short_of_out s m).nonzero
  have X := mul_pos b₀ (forward_pos s l₀)
  have V := Real.log_le_log X P
  apply le_trans (b:=(A+1)*(-Real.log (B*forward c m j))) _
  · refine N.trans_eq ?_
    rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
      Real.log_mul a₀.ne' R₀.ne']
    ring
  exact mul_le_mul (by linarith only [e]) (neg_le_neg V)
    (neg_nonneg.mpr (Real.log_nonpos (X.le.trans P) M.le)) (by linarith only [e,t])

end
end MandelbrotArea.Periods.Surgery.RootFloor
