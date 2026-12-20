module

public import MandelbrotArea.SurgeryRootFloorFixedDrop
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
# Loss of reciprocal displacement along a quadratic orbit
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

/-- Relative expansion along a segment of the unperturbed orbit. -/
@[expose] public def expansion (c : ℂ) (m n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico m n, ‖dyn c i‖ / ‖critical i c‖

public lemma expansion_nonneg (c : ℂ) (m n : ℕ) : 0 ≤ expansion c m n :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

public lemma expansion_next (c : ℂ) (l : m ≤ n) :
    expansion c m (n+1) = expansion c m n + ‖dyn c n‖/‖critical n c‖ :=
  Finset.sum_Ico_succ_top l _

public lemma step_distance (c x z : ℂ) :
    dist (quad c x) (quad c z) ≤ dist x z*(2*‖z‖+dist x z) := by
  rw [dist_eq_norm,dist_eq_norm,show quad c x - quad c z = (x-z)*(z+z+(x-z)) by
    unfold quad; ring,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  linarith only [norm_add_le z z,norm_add_le (z+z) (x-z)]

public lemma reciprocal_step (a : 0 < A) (b : 0 < B) (p : 0 < r) (q : 0 < R)
    (l : R ≤ r*(2*A+r)) :
    B/r ≤ 2*A*B/R + B/(2*A) := by
  apply le_trans (b:=2*A*B/(r*(2*A+r)) + B/(2*A))
  · field_simp
    linarith only [sq_nonneg r]
  exact add_le_add_left (div_le_div_of_nonneg_left (by positivity) q l) _

/-- The reciprocal of the normalized displacement loses at most
half the relative expansion at each step. -/
public lemma loss_step (s : c ∉ attracting) (n : ℕ)
    (w : (quad c)^[n+1] z ≠ critical (n+1) c) :
    ‖dyn c n‖/dist ((quad c)^[n] z) (critical n c) ≤
      ‖dyn c (n+1)‖/dist ((quad c)^[n+1] z) (critical (n+1) c) +
      (‖dyn c n‖/‖critical n c‖)/2 := by
  have q := dist_pos.mpr w
  have v : (quad c)^[n] z ≠ critical n c := by
    intro h
    apply w
    rw [iterate_succ_apply',h]
    rfl
  have L₀ := reciprocal_step (norm_pos_iff.mpr (LocalSize.no_zero s n))
    (norm_pos_iff.mpr (no_short_of_out s n).nonzero) (dist_pos.mpr v) q
    (by rw [iterate_succ_apply'];exact step_distance _ _ _)
  rw [critical_step,show (‖dyn c n‖/‖critical n c‖)/2 = ‖dyn c n‖/(2*‖critical n c‖) by ring]
  exact L₀

end
end MandelbrotArea.Periods.Surgery.RootFloor
