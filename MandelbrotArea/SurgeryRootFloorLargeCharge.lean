module

public import MandelbrotArea.SurgeryRootFloorPowerCharge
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
# An absolute bound for a large cumulative drop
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

/-- Above a logarithmic threshold on the drop factor, the sum
over the entire interval has an absolute positive lower bound. -/
public theorem large_charge :
    ∃ A C : ℝ, 1 ≤ A ∧ 1 ≤ C ∧ ∀ {c y : ℂ} {m n : ℕ} {d T : ℝ},
      c ∈ exceptional → 0 < d → 1 < T → 0 < m → y ∈ zeros c n → dist y c ≤ d →
      (∀ i < m, ∀ x, (quad c)^[i] x = 0 → 4*T*d ≤ dist x c) →
      2*Real.log (C*((m:ℝ)+1)^3/(T*d)) ≤ T+1 →
      1 ≤ A*forward c m n := by
  obtain ⟨B,C,b,a,H⟩ := time_window
  have e := Real.one_le_exp_iff.mpr (show (0:ℝ) ≤ 1 by norm_num)
  refine ⟨Real.exp 1*B,C,one_le_mul_of_one_le_of_one_le e b,a,?_⟩
  intro c y m n d T s o t l Y W G L₀
  have Z := (H s o t l Y W G).trans L₀
  have u := le_of_mul_le_mul_left (Z.trans_eq (mul_one _).symm)
    (by linarith only [t] : 0 < T+1)
  have M : m ≤ n := by
    obtain ⟨i,I,X⟩ := Y
    by_contra! v
    linarith only [G i (I.trans_lt v) y X,W,mul_lt_mul_of_pos_right t o,o]
  have J := mul_pos (one_pos.trans_le b) (forward_pos s.2 M)
  rw [mul_assoc,← Real.exp_log J,← Real.exp_add,Real.one_le_exp_iff]
  linarith only [u]

end
end MandelbrotArea.Periods.Surgery.RootFloor
