module

public import MandelbrotArea.SurgeryRootFloorPowerInterval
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
# An estimate uniform in the drop factor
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

/-- The constant is independent of the gap ratio. A loss
at the start of the interval enters with an inverse linear weight in T. -/
public theorem wide_interval :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c z : ℂ} {m n : ℕ} {d T : ℝ},
      c ∉ attracting → ‖dyn c (m+1)‖ ≤ 1 → 0 < d → 1 < T → m ≤ n →
      (quad c)^[n] z = 0 → dist z c ≤ d →
      (∀ i ≤ m, ∀ x, (quad c)^[i] x = 0 → 2*T*d ≤ dist x c) →
      (T+1)*(-Real.log (d*expansion c m (n+1))) ≤
        2*(Real.log C - Real.log (T*d*‖dyn c m‖/‖critical m c‖)) := by
  obtain ⟨C,b,H⟩ := free_derivative le_rfl one_pos
  refine ⟨C,b,?_⟩
  intro c z m n d T s E o t l Z y G
  have e := one_pos.trans t
  obtain ⟨x,v,X⟩ := root_peak s l Z y
  have J := H s E (mul_pos e o) (fun i I w W ↦ by
    rw [← mul_assoc,one_add_one_eq_two]
    exact G i I w W)
  rw [one_mul] at J
  have A := (iterate_entire c m).deriv.mono (subset_univ (ball c (T*d)))
  have M := harnack_ratio t o A (fun z w ↦ (J z w).1) (fun z w ↦ (J z w).2) v
    (S:=d*expansion c m (n+1)) (by rw [(state c c m).2.deriv];exact X)
  have r₀ := norm_pos_iff.mpr (LocalSize.no_zero s m)
  have v₀ := norm_pos_iff.mpr (no_short_of_out s m).nonzero
  have a := one_pos.trans_le b
  rw [(state c c m).2.deriv,Real.log_div (by positivity) (mul_pos e o).ne',
    Real.log_mul a.ne' r₀.ne'] at M
  rw [Real.log_div (by positivity) r₀.ne',Real.log_mul (mul_pos e o).ne' v₀.ne']
  unfold dyn at *
  exact M.trans_eq (by ring)

public theorem first_step :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {m : ℕ} {d T : ℝ}, c ∉ attracting →
      0 < d → 1 < T → B*‖dyn c (m+1)‖ < 1 →
      (∀ i < m, ∀ x, (quad c)^[i] x = 0 → 4*T*d ≤ dist x c) →
      ∀ i ≤ m, ∀ x, (quad c)^[i] x = 0 → 2*T*d ≤ dist x c := by
  obtain ⟨B,b,H⟩ := fixed_floor one_pos
  refine ⟨B,b,?_⟩
  intro c m d T s _ _ E G i I x X
  by_contra! e
  apply E.not_ge
  refine H s ⟨i,I,X⟩ ?_
  intro j l z Z
  linarith only [e,G j l z Z]

end
end MandelbrotArea.Periods.Surgery.RootFloor
