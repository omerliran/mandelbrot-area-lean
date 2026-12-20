module

public import MandelbrotArea.SurgeryRootFloorCollar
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
# Derivative comparison via walks from a terminal root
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

public lemma balance_walk (q m : ℕ) (b : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c x y z : ℂ} {n : ℕ} {R : ℝ},
      Punctures.Landing c x n → 0 < R →
      Punctures.Walk (Punctures.Guard c n R q) (R/16) y z m →
      Punctures.Balance c x n B y → Punctures.Balance c x n C z := by
  induction m generalizing B with
  | zero =>
    refine ⟨B,b,?_⟩
    intro c x y z n R h p W A
    cases W
    exact A
  | succ m ih =>
    obtain ⟨C,a,F⟩ := ih (Punctures.localCost_one b q)
    refine ⟨C,a,?_⟩
    intro c x y z n R h p W A
    cases W with
    | cons g d V =>
      exact F h p V (h.spread p g A (by rw [dist_comm];linarith only [p,d]))

/-- Compare derivatives at any two points of a disk using a
single terminal root as reference and local bounds on the number of roots. -/
public theorem guard_derivative (q : ℕ) (p : 0 < η) (T : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c x y z : ℂ} {n : ℕ} {d : ℝ},
      0 < d → Punctures.Landing c x n → dist x c ≤ T*d →
      (∀ w, dist w c ≤ T*d → Punctures.Guard c n (η*d) q w) →
      dist y c ≤ T*d → dist z c ≤ T*d →
      ‖mulAt c y n‖ ≤ C*‖mulAt c z n‖ := by
  obtain ⟨m,u⟩ := pow_unbounded_of_one_lt (16*T/η) (by norm_num : (1:ℝ) < 2)
  let l : ℕ := 2^m+2^m
  obtain ⟨B,b,F⟩ := balance_walk q l le_rfl
  refine ⟨Punctures.lengthCost q B l,Punctures.lengthCost_one b l,?_⟩
  intro c x y z n d e h X G Y Z
  have a : T*d ≤ 2^m*((η*d)/16) := by
    linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ p).mp u) e]
  let P := Punctures.Guard c n (η*d) q
  have U (w) (W : dist w c ≤ T*d) : Punctures.Walk P ((η*d)/16) w c (2^m) := by
    apply Punctures.Walk.segment (W.trans a)
    exact fun z v ↦ G _ (by linarith only [v,W,dist_nonneg (x:=w) (y:=z)])
  have V (w) (W : dist w c ≤ T*d) : Punctures.Walk P ((η*d)/16) c w (2^m) := by
    rw [dist_comm] at W
    apply Punctures.Walk.segment (W.trans a)
    intro z v
    apply G
    rw [dist_comm]
    linarith only [v,W,dist_nonneg (x:=z) (y:=w)]
  have J := F h (mul_pos p e) ((U x X).join (V y Y)) h.start
  exact (h.chain (mul_pos p e) ((U y Y).join (V z Z)) J).1

end
end MandelbrotArea.Periods.Surgery.RootFloor
