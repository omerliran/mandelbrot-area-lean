module

public import MandelbrotArea.TileGrowthWandering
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
# Subexponential growth or a family of large wandering continua
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

/-- An obstruction in the intersection of the towers. Disjointness
between limits and disjointness of the iterates of each single limit
are separate requirements. -/
@[expose] public def FamilyAt (c : ℂ) (t : ℝ) : Prop :=
  ∃ F : (ℕ → Bool) → Set ℂ, Pairwise (fun ω τ ↦ Disjoint (F ω) (F τ)) ∧
    ∀ ω, F ω ⊆ core c ∧ IsCompact (F ω) ∧ IsConnected (F ω) ∧
      t ≤ diam (F ω) ∧ (F ω ∩ orbitSet c).Nonempty ∧
      Pairwise (fun i j : ℕ ↦ Disjoint ((quad c)^[i] '' F ω) ((quad c)^[j] '' F ω))

public theorem family_at (s : InfiniteReturns c)
    (w : ∀ᶠ q : ℕ in atTop, ∀ U V, Level c q U V → 1/2 < fraction c q U t) :
    FamilyAt c t := by
  obtain ⟨a⟩ := BranchTile.start s w
  refine ⟨BranchTile.limitSet s a,BranchTile.separate s a,?_⟩
  intro ω
  obtain ⟨K,H,D,G⟩ := BranchTile.survives s a ω
  exact ⟨BranchTile.inside s a ω,K,H,D,G,BranchTile.wandering s a ω⟩

/-- A dichotomy independent of any hypothesis about parameter-space
disks or area. -/
public theorem alternative (s : InfiniteReturns c) :
    (∀ L : ℝ, 1 < L → ∃ K : ℝ, 0 < K ∧ ∀ n, ‖dyn c n‖ ≤ K*L^n) ∨
      ∃ t : ℝ, 0 < t ∧ FamilyAt c t := by
  by_cases h : SmallShare c
  · exact Or.inl fun _ l ↦ slow s (infrequent s h) l
  right
  by_contra! g
  apply h
  refine ⟨1/2,by norm_num,by norm_num,?_⟩
  intro t v N
  by_contra! y
  apply g t v
  apply family_at s
  filter_upwards [eventually_ge_atTop N] with q l U V H
  exact y q U V H l

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
