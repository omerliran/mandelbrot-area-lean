module

public import MandelbrotArea.TileGrowthSpacing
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
# Starting the diameter comparison at the critical value
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

/-- Start at the tile of the critical value. One complete turn
uses the indices 1 through q. -/
@[expose] public def width (c : ℂ) (q : ℕ) (U : Set ℂ) (i : ℕ) :=
  diam (tile c q U (i+1))

public lemma tile_compact (h : Level c q U V) (i : ℕ) :
    IsCompact (tile c q U i) :=
  h.restriction.compact.image (entire _ _).continuous

public lemma first (h : Level c q U V) : c ∈ tile c q U 1 := by
  exact ⟨0,h.critical,by simp [quad]⟩

public lemma through (h : Level c q U V) (s : InfiniteReturns c) :
    0 < width c q U 0 := by
  have g : (quad c)^[q] c ∈ tile c q U 1 := tile_next 1 (first h)
  refine diam_pos ⟨_,first h,_,g,?_⟩ (tile_compact h 1).isBounded
  obtain ⟨n,k⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
  rw [k,← critical_eq,critical]
  intro l
  exact s.no_center n (sq_eq_zero_iff.mp (by linear_combination -l))

public lemma wrap_width (h : Level c q U V) :
    width c q U q ≤ width c q U 0 := by
  refine diam_mono ?_ (tile_compact h 1).isBounded
  rintro _ ⟨z,a,rfl⟩
  rw [add_comm q 1,iterate_add_apply]
  exact ⟨_,Level.advance a,rfl⟩

public lemma follows (i : ℕ) : MapsTo (quad c) (tile c q U i) (tile c q U (i+1)) := by
  intro x h
  simpa only [iterate_one,add_comm 1] using tile_add h 1

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
