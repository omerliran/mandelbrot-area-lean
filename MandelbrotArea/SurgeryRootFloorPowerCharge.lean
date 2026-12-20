module

public import MandelbrotArea.SurgeryRootFloorTimeWindow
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
# A power estimate without derivative restrictions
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

variable {N : ℕ}

/-- A forward derivative estimate valid without any derivative
hypothesis at the start or end. -/
public theorem power_charge (h : 2 ≤ N) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c z : ℂ} {m n : ℕ} {d : ℝ},
      c ∉ attracting → 0 < d → m ≤ n → (quad c)^[n] z = 0 → dist z c ≤ d →
      (∀ x ∈ zeros c n, d ≤ dist x c) →
      (∀ i < m, ∀ x, (quad c)^[i] x = 0 → (2*N:ℝ)*d ≤ dist x c) →
      d*‖dyn c m‖/‖critical m c‖ ≤ A*(forward c m n)^N := by
  obtain ⟨C,b,H⟩ := power_interval h
  obtain ⟨B,a,G⟩ := through_start N h
  let A := max (C*scaleCost^N) (scaleCost*B^N)
  have P := one_pos.trans_le scale_one
  have e := one_pos.trans_le a
  have v := one_pos.trans_le b
  refine ⟨A,(one_le_mul_of_one_le_of_one_le b (one_le_pow₀ scale_one)).trans
    (le_max_left _ _),?_⟩
  intro c z m n d s o l Z Y V W
  have q := forward_pos s l
  have M := relative_forward s le_rfl V l
  have J := forward_first c l
  rcases lt_or_ge (B*forward c m n) 1 with u|u
  · have L₀ := (mul_le_mul_of_nonneg_left J e.le).trans_lt u
    have D₀ := (le_mul_of_one_le_left (norm_nonneg _) a).trans L₀.le
    apply (H s D₀ o l Z Y (G s L₀ W)).trans
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_pos o (expansion_pos s l)).le M N) v.le)
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  have I : ‖dyn c m‖/‖critical m c‖ ≤ expansion c m (n+1) :=
    Finset.single_le_sum (f:=fun i ↦ ‖dyn c i‖/‖critical i c‖)
      (fun _ _ ↦ by positivity) (Finset.mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_of_le l⟩)
  rw [mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left I o.le).trans
  apply M.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg q.le N))
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_left q.le a).trans (le_self_pow₀ u (by omega))) P.le

end
end MandelbrotArea.Periods.Surgery.RootFloor
