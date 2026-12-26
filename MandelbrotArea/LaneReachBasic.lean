module

public import MandelbrotArea.LaneRecordMain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Expanding reachable marks one new disk at a time
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open scoped ENNReal
variable {Λ : Type} {Idx : Type} {S : Layout Idx} {E : Passage S} {X : Side S}
  {G H : ℂ → ℂ} {V W : ℂ → ℝ} {L : ℝ → ℂ}
  {A D : Set ℂ} {J K : Set ℝ} {a b s t k r : ℝ} {n : ℕ} {z : ℂ}
  {i : Idx} {R : Set (Lane S × Bool)} {F : Λ → ℂ → ℂ} {Q : ℂ → ℂ} {a₀ : ℂ}
  {Y : Side S} {E' : Passage S} {τ ξ η : C(I,ℂ)} {m j u k₀ N : ℕ}
  {x : ℂ} {P : ℂ ≃ₜ ℂ} {B : Layout (Fin (m+1))}
  {ψ φ : ℂ → ℂ} {T : ℕ → ℂ → ℂ} {b₀ : Sizes} {δ : ℝ}
  {l k' : Lane S × Bool} {θ ω : ℝ} {q : ℕ}
  {f g : ↥disk → ℂ} {b₁ : ℂ}
  {D₀ : Idx → Set ℂ} {α : ℕ → ℝ} {u₀ : ℕ → ℕ} {h₀ d₀ : ℕ}

/-- The next pool of possible marks preserves the old pool and adds
all terminals reached by a selected step, grouped by projected label. -/
@[expose] public def Layout.enlarge (S : Layout Idx) (Q : ℂ → ℂ) (θ : ℝ)
    (D₀ : Idx → Set ℂ) (i : Idx) :=
  D₀ i ∪ ⋃ l ∈ S.incoming i θ, ⋃ a ∈ D₀ (Lane.source l), Lane.arrivals l Q a

/-- Step zero has just the primary mark. Each fresh arrival allows
a new threshold. Revisits do not require a new step. -/
@[expose] public def Layout.reached (S : Layout Idx) (Q : ℂ → ℂ) (α : ℕ → ℝ) :
    ℕ → Idx → Set ℂ
  | 0 => fun i => {S.chart i 0}
  | h+1 => S.enlarge Q (α h) (S.reached Q α h)

@[expose] public def Layout.accessible (S : Layout Idx) (Q : ℂ → ℂ) (α : ℕ → ℝ)
    (h : ℕ) (a : ℂ) :=
  ∃ i, a ∈ S.reached Q α h i ∧ Q a = S.chart i 0

/-- Upper bound per label after h enlargements with d sheets per lane
and at most u(k) incoming choices at step k. -/
@[expose] public def reachBound (d : ℕ) (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => (1+d*u h)*reachBound d u h

public theorem Layout.reached_mono (S : Layout Idx) (Q : ℂ → ℂ) (α : ℕ → ℝ) :
    Monotone (S.reached Q α) := by
  refine monotone_nat_of_le_succ fun h i => ?_
  rw [Layout.reached]
  exact subset_union_left

public theorem Layout.accessible_mono (v : S.accessible Q α h₀ a₀) (p : h₀ ≤ n) :
    S.accessible Q α n a₀ := by
  obtain ⟨i,a,b⟩ := v
  exact ⟨i,S.reached_mono Q α p i a,b⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
