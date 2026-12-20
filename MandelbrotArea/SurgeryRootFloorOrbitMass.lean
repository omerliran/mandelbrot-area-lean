module

public import MandelbrotArea.SurgeryRootFloorShiftInterior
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
# Local upper bounds for reciprocal derivative mass
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

open SummableOrbit
variable {u b : ℕ → ℂ}

variable {Z : ℕ → ℂ} {t : ℤ}

variable {U W V : ℤ → ℂ} {G : ℤ → Set ℂ}

variable {α β γ : ℝ} {J : Finset ℤ}

/-- A local upper bound for all late normalized visit masses.
The same radius works for every sufficiently long cutoff. -/
@[expose] public def Limited (c x : ℂ) (α : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ I : Finset ℕ,
    (∀ i ∈ I, i ≤ n ∧ dist (critical i c) x ≤ r) →
    (∑ i ∈ I, ‖dyn c i‖⁻¹) ≤ α*weights c n

@[expose] public def MassBound (c x : ℂ) (A : ℝ) :=
  ∀ α : ℝ, A < α → Limited c x α

public lemma from_point_pos (c x : ℂ) (m : ℕ) : 0 < from_point c x m := by
  have p : 0 ∈ Finset.range (m+1) := Finset.mem_range.mpr (Nat.succ_pos _)
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f:=fun j ↦ ‖mulAt c x j‖⁻¹)
    (fun j _ ↦ by positivity) p)
  simp [mulAt,orbit]

public theorem orbit_mass (s : InfiniteReturns c) (a : x ∈ orbitSet c) (m : ℕ) :
    MassBound c x (18/from_point c x m) := by
  intro α v
  obtain ⟨R,p,H⟩ := at_sample s a m
  let r := min R 1
  have w : 0 < r := lt_min p one_pos
  have f := from_point_pos c x m
  have g := sub_pos.mpr ((div_lt_iff₀ f).mp v)
  refine ⟨r/2,half_pos w,?_⟩
  filter_upwards [(divergent s).eventually
    (eventually_ge_atTop (64/r*from_point c x m/(α*from_point c x m-18)))] with n b I t
  have j := (H.shrink (min_le_left R 1)).complete s w (min_le_right _ _) t
  apply le_of_mul_le_mul_right _ f
  linarith only [j,(div_le_iff₀ g).mp b]

end
end MandelbrotArea.Periods.Surgery.RootFloor
