module

public import MandelbrotArea.TileGrowthWrap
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
# Each limiting continuum is a whole connected component
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

namespace BranchTile

variable {a : BranchTile c t} {ω : ℕ → Bool} {s : InfiniteReturns c}

/-- There is no additional part of the same connected component
outside the limit of the branch. -/
public theorem component (e : x ∈ limitSet s a ω) :
    limitSet s a ω = connectedComponentIn (core c) x := by
  have H := inside s a ω
  refine ((survives s a ω).2.1.isPreconnected.subset_connectedComponentIn e H).antisymm ?_
  intro y Y
  refine mem_iInter.mpr ?_
  intro n
  let D := chain s a ω n
  have h : x ∈ D.region := mem_iInter.mp e n
  obtain ⟨j,p,g⟩ := connectedComponentIn_subset _ _ Y _ _ _ D.level
  have v := same_label s D.level (connectedComponentIn_subset _ _)
    isPreconnected_connectedComponentIn (Nat.mod_lt _ D.level.pos) p
    (mem_connectedComponentIn (H e)) Y
    (tile_mod (show x ∈ tile c D.period D.src (D.index.val+1) from h)) g
  change y ∈ tile c D.period D.src (D.index.val+1)
  rwa [positive_tile D.level D.index,v]

end BranchTile

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
