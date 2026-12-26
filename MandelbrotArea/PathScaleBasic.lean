module

public import MandelbrotArea.PathRejectMain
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
# A threshold schedule with uniform loss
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
  {U : Set ℂ} {p : ℂ → C(I,ℂ) → Prop} {w w' : List C(I,ℂ)}
  {n₀ : ℕ}
  {d h i₀ : ℕ} {y : ℝ}

/-- Size bound for the successive pools with the specified schedule. -/
@[expose] public def poolBound (d h : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => (1+d*(1400*d*h*poolBound d h i))*poolBound d h i

/-- The allowed number of choices at a label at step i. -/
@[expose] public def choiceQuota (d h i : ℕ) := 1400*d*h*poolBound d h i

/-- Lower the threshold as the number of possible departures grows. -/
@[expose] public def widthCut (d h : ℕ) (ω : ℝ) (i : ℕ) := ω / choiceQuota d h i

/-- Number of disjoint traversals sufficient for the long-path loss. -/
@[expose] public def visitLimit (d h : ℕ) := 200*d*poolBound d h h

/-- The additive loss per label is independent of the actual widths. -/
@[expose] public def cutoffCost (d h : ℕ) :=
  4 * Real.exp π * d * ∑ i : Fin h, (poolBound d h i:ℝ)

public theorem reach_pool (d h : ℕ) (i : ℕ) :
    reachBound d (choiceQuota d h) i = poolBound d h i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [reachBound,ih,poolBound,choiceQuota]

public theorem pool_pos (d h i : ℕ) : 0 < poolBound d h i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih => rw [poolBound]; positivity

public theorem quota_pos (a : 0 < d) (b : 0 < h) (i : ℕ) : 0 < choiceQuota d h i := by
  have := pool_pos d h i
  unfold choiceQuota
  positivity

public theorem limit_pos (a : 0 < d) (h : ℕ) : 0 < visitLimit d h := by
  have := pool_pos d h h
  unfold visitLimit
  positivity

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
