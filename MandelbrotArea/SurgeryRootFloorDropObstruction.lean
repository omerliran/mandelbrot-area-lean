module

public import MandelbrotArea.SurgeryRootFloorDropReturn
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
# An earlier derivative obstruction for every fixed power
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

open QuadTransfer.Bands.Test.Prefix

/-- A sufficient condition stated entirely in terms of the orbit
and a relative decrease in distance to preimages. -/
public theorem power_drop (k : 1 ≤ K) (N : ℕ) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ {c : ℂ}, c ∉ attracting →
      (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K ∧
        (∃ y ∈ zeros c n, ∀ z ∈ zeros c (n-1), T*dist y c ≤ dist z c) ∧
        ∀ i < n, ‖critical n c‖^N ≤ ‖critical i c‖^N*‖dyn c (i+1)‖) → Ample c := by
  obtain ⟨A,a,F⟩ := drop_return
  obtain ⟨L,D,l,d,H⟩ := TerminalPacking.exact_period k le_rfl (Nat.cast_nonneg (α:=ℝ) N)
  let T := max 2 (A*L^2*K^2)
  have b : 2 ≤ T := le_max_left ..
  refine ⟨T,b,?_⟩
  intro c s h
  apply VariableDisk.repeated d
  apply (h.and_eventually (eventually_gt_atTop 0)).mono
  rintro n ⟨⟨u,⟨y,Y,G⟩,v⟩,j⟩
  have r : 1 ≤ L := by linarith only [l]
  have Q := (F s r k u Y (fun i m z Z ↦
    (mul_le_mul_of_nonneg_right (le_max_right 2 _) dist_nonneg).trans
      (G _ ⟨i,by omega,Z⟩))).2.2
  apply H s j u (Powers.weaker Q (le_mul_of_one_le_right
    (zero_le_one.trans r) (Real.one_le_sqrt.mpr k)))
  intro i I
  have P := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have U := norm_pos_iff.mpr (LocalSize.no_zero s i)
  have W := norm_pos_iff.mpr (no_short_of_out s (i+1)).nonzero
  rw [one_mul,Real.exp_nat_mul,stretch,Real.exp_log (div_pos U P),
    div_pow,← one_div,div_le_div_iff₀ W (pow_pos P N),one_mul]
  exact v _ I

/-- Under failure of coverage, an arbitrarily deep spatial drop
with bounded terminal derivative requires a correspondingly small
earlier derivative, for every fixed power of the orbit ratio. -/
public theorem drop_obstruction (s : InfiniteReturns c) (f : ¬Ample c)
    (k : 1 ≤ K) (N : ℕ) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K →
      (∃ y ∈ zeros c n, ∀ z ∈ zeros c (n-1), T*dist y c ≤ dist z c) →
      ∃ i < n, ‖critical i c‖^N*‖dyn c (i+1)‖ < ‖critical n c‖^N := by
  obtain ⟨T,t,H⟩ := power_drop k N
  refine ⟨T,t,?_⟩
  by_contra q
  apply f
  apply H s.exceptional_mem.2
  apply (not_eventually.mp q).mono
  intro n e
  push Not at e
  exact e

end
end MandelbrotArea.Periods.Surgery.RootFloor
