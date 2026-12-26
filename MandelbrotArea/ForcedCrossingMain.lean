module

public import MandelbrotArea.ForcedCrossingSelect
public import MandelbrotArea.ForcedCrossingEdges
public import MandelbrotArea.BaseDiagonalMain

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Exponentially many disjoint groups of forced crossings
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
/-- Uniqueness upstairs for a family of paths with prescribed distinct
ends, before a single extra inverse mark has been filled. -/
@[expose] public def DistinctEndsUp (m : ℕ) (x : ℂ) (P : ℂ ≃ₜ ℂ)
    (X : Set C(I,ℂ)) (j : ℕ) : Prop :=
  ∀ ⦃γ η : C(I,ℂ)⦄, (projectPath x P)^[j] γ ∈ X → (projectPath x P)^[j] η ∈ X →
    γ 0 = η 0 → γ 1 = η 1 → γ 0 ≠ γ 1 →
      Same ((P ∘ quad x)^[j] ⁻¹' labels m x) γ η

/-- A diagram and realizations give exponentially many forced groups
of crossings at full-period depths. Both the projected labels within
a group and the lifted edge classes can be read off the endpoints. -/
public theorem MarkedBlock.crossings (h : MarkedBlock r b m n x ψ φ s G k P)
    (v : labels m x ⊆ K) (i : (a₀:ℂ) ∉ K)
    (o : Framed (invertAt a₀ '' labels m x) (invertAt a₀ '' K))
    (z : Depicts (labels m x) K X) (y : Realized m x P X)
    (d : a ∈ labels m x) (e : c ∈ labels m x) (ne : a ≠ c)
    (j : ℕ) (u : Steps (strand x P X (j*(m+1))) a l c) :
    DistinctEndsUp m x P X (j*(m+1)) ∧
    ∃ (V : Finset ℂ) (E : ℂ → Set ℂ), 2^j ≤ V.card ∧
      Crossings (strand x P X (j*(m+1))) a c (P ∘ quad x)^[j*(m+1)] V E ∧
      ∀ t ∈ V, (E t).Finite ∧ (P ∘ quad x)^[j*(m+1)] t ∈ labels m x ∧
        MapsTo (P ∘ quad x)^[j*(m+1)] (E t) (labels m x) := by
  obtain ⟨α,g,t,b₀,p⟩ := seed_for_diagram h.cycle.labels_size.1 v ⟨a,d⟩ i o
  obtain ⟨β,w,f⟩ := h.cycle.rays h.pos g.1 t
  subst α
  have inc : X ⊆ late (labels m x) β := w.includes h.cycle h.pos y
    (fun _ m => z.avoids p m)
  have un := h.unique_of_ribbon w b₀ g
  constructor
  · exact fun _ _ q r => w.unique_above h.cycle h.pos un (inc q) (inc r)
  have sub : ∀ ⦃t b⦄, strand x P X (j*(m+1)) t b → webGraph m x P β (j*(m+1)) t b := by
    rintro _ _ ⟨q,γ,i',l',u'⟩
    exact ⟨q,γ,i',l',inc u'⟩
  obtain ⟨V,E,r',f'⟩ := u.crossings sub (fun _ _ q => webGraph.back q)
    (h.diagonals w b₀ g _) (l := 2^j) (fun _ q => h.doubling w un d e ne j q)
    (fun _ _ q => w.different h.cycle h.pos q)
  refine ⟨V,E,r',f',?_⟩
  intro t s
  obtain ⟨b,_,k'⟩ := f'.hit (fun _ _ q => q) u t s
  exact ⟨f'.finite s h.cycle.labels_size.1 (fun _ _ h => (strand.ends (sub h)).2),
    (strand.ends (sub k')).1,fun _ l => (strand.ends (sub (f'.edges t s _ l).1)).2⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
