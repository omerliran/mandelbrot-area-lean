module

public import MandelbrotArea.SurgeryRootFloorReciprocalLoss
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
# Accumulated relative expansion before a new preimage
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

public theorem loss_interval (s : c ∉ attracting) (l : m ≤ n)
    (w : (quad c)^[n] z ≠ critical n c) :
    ‖dyn c m‖/dist ((quad c)^[m] z) (critical m c) ≤
      ‖dyn c n‖/dist ((quad c)^[n] z) (critical n c) + expansion c m n/2 := by
  induction n, l using Nat.le_induction with
  | base => simp [expansion]
  | succ n l ih =>
    have q : (quad c)^[n] z ≠ critical n c := by
      intro h
      apply w
      rw [iterate_succ_apply',h]
      rfl
    rw [expansion_next c l]
    linarith only [ih q,loss_step s _ w]

/-- Charge for a terminal root, with full weight on the last term
and half weight on the intervening relative derivatives. -/
public theorem loss_to_root (s : c ∉ attracting) (l : m ≤ n)
    (w : (quad c)^[n] z = 0) (u : dist ((quad c)^[m] z) (critical m c) ≤ R*‖dyn c m‖) :
    1 ≤ R*(‖dyn c n‖/‖critical n c‖+expansion c m n/2) := by
  have y : (quad c)^[n] z ≠ critical n c := by rw [w]; exact (LocalSize.no_zero s n).symm
  have t : (quad c)^[m] z ≠ critical m c := by
    intro h
    apply y
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.add_comm,iterate_add_apply,h,critical_eq,← iterate_add_apply,← critical_eq]
  have v := loss_interval s l y
  rw [w,dist_zero_left] at v
  have b := (div_le_iff₀ (dist_pos.mpr t)).mp v
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (no_short_of_out s m).nonzero)
  have g := expansion_nonneg c m n
  linarith only [b,mul_le_mul_of_nonneg_left u
    (show 0 ≤ ‖dyn c n‖/‖critical n c‖+expansion c m n/2 by positivity)]

public theorem cost_to_root (s : c ∉ attracting) (l : m ≤ n)
    (w : (quad c)^[n] z = 0) (p : 0 ≤ R)
    (u : dist ((quad c)^[m] z) (critical m c) ≤ R*‖dyn c m‖) :
    1 ≤ R*expansion c m (n+1) := by
  apply (loss_to_root s l w u).trans
  rw [expansion_next c l]
  exact mul_le_mul_of_nonneg_left (by linarith only [expansion_nonneg c m n]) p

end
end MandelbrotArea.Periods.Surgery.RootFloor
