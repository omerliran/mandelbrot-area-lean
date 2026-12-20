module

public import MandelbrotArea.TileGrowthComponent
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
# Uncountably many wandering components with a common lower diameter
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

/-- Components of the common intersection that have diameter at least t,
meet the postcritical closure, and wander without intersections. -/
@[expose] public def wanderingComponents (c : ℂ) (t : ℝ) : Set (Set ℂ) :=
  {S | (∃ x ∈ orbitSet c ∩ core c, S = connectedComponentIn (core c) x) ∧
    IsCompact S ∧ IsConnected S ∧ t ≤ diam S ∧
    Pairwise (fun i j : ℕ ↦ Disjoint ((quad c)^[i] '' S) ((quad c)^[j] '' S))}

public lemma binary_range {α : Type} (F : (ℕ → Bool) → α) (p : Injective F) :
    ¬(range F).Countable := by
  intro H
  obtain ⟨g,G⟩ := H.exists_eq_range (range_nonempty _)
  have A (n : ℕ) : ∃ ω, F ω = g n := by
    change g n ∈ range F
    rw [G]
    exact ⟨n,rfl⟩
  choose v D using A
  let ω : ℕ → Bool := fun i ↦ !(v i i)
  have P : F ω ∈ range g := G ▸ (show F ω ∈ range F from ⟨_,rfl⟩)
  obtain ⟨n,E⟩ := P
  have Q := congrFun (p ((D n).trans E)) n
  exact (Bool.not_eq_self _).mp Q.symm

public theorem uncountable (s : InfiniteReturns c)
    (w : ∀ᶠ q : ℕ in atTop, ∀ U V, Level c q U V → 1/2 < fraction c q U t) :
    ¬(wanderingComponents c t).Countable := by
  obtain ⟨a⟩ := BranchTile.start s w
  let F := BranchTile.limitSet s a
  have H : Injective F := by
    intro ω τ E
    by_contra d
    obtain ⟨x,X⟩ := (BranchTile.survives s a ω).2.1.nonempty
    exact disjoint_left.mp (BranchTile.separate s a d) X
      (show x ∈ F τ from E ▸ (show x ∈ F ω from X))
  intro C
  apply binary_range F H
  apply C.mono
  rintro _ ⟨ω,rfl⟩
  obtain ⟨K,D,L,x,X,Y⟩ := BranchTile.survives s a ω
  exact ⟨⟨x,⟨Y,BranchTile.inside s a ω X⟩,BranchTile.component X⟩,
    K,D,L,BranchTile.wandering s a ω⟩

/-- The countability hypothesis is imposed separately for each size.
No uniform diameter estimate on individual levels is needed. -/
public theorem countable_slow (s : InfiniteReturns c)
    (e : ∀ t : ℝ, 0 < t → (wanderingComponents c t).Countable) (l : 1 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, ‖dyn c n‖ ≤ K*L^n := by
  apply slow s _ l
  apply infrequent s
  refine ⟨1/2,by norm_num,by norm_num,?_⟩
  intro t p N
  by_contra! h
  apply uncountable s _ (e t p)
  filter_upwards [eventually_ge_atTop N] with q v U V H
  exact h q U V H v

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
