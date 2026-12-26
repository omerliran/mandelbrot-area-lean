module

public import MandelbrotArea.PairMassBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Transverse measure for one ordered pair of primary marks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a b : ℂ} {P : ℂ ≃ₜ ℂ} {K : Set ℂ} {m n h k c₀ : ℕ}
  {ψ φ : ℂ → ℂ} {s δ ε θ a₀ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {B S : Layout (Fin (m+1))} {α₀ : Fin (m+1) → ℝ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {d : DiskFrames (markSet m x P h) D χ} {F : Set (ℝ → ℂ)}
  {X : Set C(I,ℂ)} {Z : Finset (List C(I,ℂ))} {Idx : Type}

public theorem costlyLeaves.bound
    (size : Z.card ≤ c₀)
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (u : 4*(m+1) ≤ h) (depth : h ≤ 8*(m+1))
    (w : Layered m x P ψ φ s G k h D)
    (y : AtStage S x ψ φ s G k (h-4*(m+1))) (e : S.marks = labels m x)
    (apart : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (thin : ThinEnds B S α₀ ε) (small : ε ≤ 1/100) (width : ∀ i, S.width i ≤ θ)
    (l : a ∈ labels m x) (r : b ∈ labels m x)
    (fam : CrossingFamily m x P K a₀ X) (sub : projectedGaps d F (4*(m+1)) ⊆ X)
    (ne : a ≠ b) (A : Layout Idx) [Fintype (Lane A)] :
    A.transverse (fun L => L ∈ costlyLeaves d F a b Z) ≤ (θ + 4*c₀)/16 := by
  rcases (costlyLeaves d F a b Z).eq_empty_or_nonempty with empty | pos
  · have hp : 0 < θ := (S.width_pos 0).trans_le (width 0)
    simp only [empty,Set.notMem_empty,A.transverse_false]
    positivity
  obtain ⟨_,cost,tests⟩ := costlyLeaves.sixteen_cost pos size z u depth w y e apart thin
    small width l r fam sub ne
  have bound := A.test_transverse (U := fun L ↦ L ∈ costlyLeaves d F a b Z) cost tests
  rw [Nat.cast_ofNat] at bound
  linarith only [bound]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
