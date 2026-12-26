module

public import MandelbrotArea.BaseDiagonalDetour
public import MandelbrotArea.BaseDiagonalSkip
public import MandelbrotArea.BaseDiagonalBypass
public import MandelbrotArea.BaseDiagonalTest

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Local diagonals in every graph of lifted paths
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}
 {u₀ t₀ j₀ i₀ : ℕ}  {a₁ a₂ : C(ℝ,ℂ)} {β : ℕ → C(ℝ,ℂ)} {s₁ s₂ t₁ t₂ : ℝ}
  {X Y Z : Set C(I,ℂ)} {ρ τ : C(I,ℂ)} {a' b' : ℂ}
  {α : C(ℝ,ℂ)} {D₁ D₂ : C(ℂ,ℂ)} {A₀ A₁ : I × I → ℂ} {v w : I}
  {C₀ C₁ : ℝ × ℝ → ℂ} {ε : ℝ} {B₀ B₁ : C(Icc (0:ℝ) ε, C(I,ℂ))}
  {a₀ : ℝ} {T₀ : ℂ ≃ₜ ℂ}
/-- Test the two routes separately against each ray. The two-edge
route works unless the tested ray starts at the middle vertex.
In that case the detour works. A single window common to their
finitely many edges then identifies all the resulting classes. -/
public theorem MarkedBlock.base_diagonals (h : MarkedBlock r b m n x ψ φ s G k P)
    (v : Rays m x P β) (g : InjOn (β 0) (Ici 0)) (o : Ribbon (labels m x) (β 0)) :
    Diagonals (webGraph m x P β 0) id := by
  intro a z c u y ne det
  have aM : a ∈ labels m x := (strand.ends u).1
  have zM : z ∈ labels m x := (strand.ends u).2
  have cM : c ∈ labels m x := (strand.ends y).2
  obtain ⟨i,sl,α,δ,η⟩ := ((v.window g h.push h.cycle h.life).and
    ((webGraph.dual u).and ((webGraph.dual y).and (det.dual aM)))).exists
  have f (j : ℕ) (_ : j ≤ m) := (v.ribbon h.cycle h.pos o (j+i)).foldable
  have fin := h.cycle.labels_size.1
  obtain ⟨D,t⟩ := sl.composite f
  refine ⟨dual_late (sl.unique fin f) aM cM ne ?_,ne⟩
  filter_upwards [α,δ,η] with l A C B
  rcases eq_or_ne z (β l 0) with e|e
  · refine (B D t ?_).resolve_left ne
    intro x b' w i₀ j₀ k₀ r' first last
    exact first.bypass last t fin i₀ j₀ k₀ (v.near_free k₀ (e ▸ r'))
  exact (A D t).bypass (C D t) t fin aM cM zM (v.near_free zM e)

/-- Local diagonals with injective projection of their endpoints,
at arbitrary inverse depth. -/
public theorem MarkedBlock.diagonals (h : MarkedBlock r b m n x ψ φ s G k P)
    (v : Rays m x P β) (g : InjOn (β 0) (Ici 0)) (o : Ribbon (labels m x) (β 0))
    (j : ℕ) : Diagonals (webGraph m x P β j) (P ∘ quad x)^[j] :=
  v.diagonals h.cycle h.pos (h.base_diagonals v g o) j

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
