module

public import MandelbrotArea.RayStripAxis

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The opposite chart misses the chosen lifted slit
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

/-- The opposite copy of every point of the lifted chart is over
an unmarked point, but cannot lie on the chosen lifted ray. -/
public theorem RayChart.opposite (h : RayChart (labels m x) α L C₀)
    (w : Cycles m x P) (v : RayChart (labels m x) a₁ L C₁)
    (e : ∀ y ∈ insert (0,0) (band L), (P ∘ quad x) (C₁ y) = C₀ y)
    (t : z ∈ C₁ '' band L) :
    -z ∉ labels m x ∧ -z ∉ slit a₁ := by
  obtain ⟨y,r,rfl⟩ := t
  have p : (P ∘ quad x) (-C₁ y) = C₀ y :=
    (negate_project x P _).trans (e _ (Or.inr r))
  constructor
  · intro u
    apply h.free r
    rw [← p]
    exact w.maps u
  intro u
  obtain ⟨y',q,i⟩ := v.slit_in u
  have eq : C₀ y' = C₀ y := by rw [← e _ (Or.inr q),i,p]
  have j := h.inj q r eq
  subst y'
  exact v.off_zero r (neg_eq_self.mp i.symm)

public theorem band_upper {r : Icc (0:ℝ) ε} (q : ε < L) :
    (r.val,r.val) ∈ insert (0,0) (band L) := by
  rcases r.property.1.eq_or_lt with p|p
  · simp [← p]
  exact Or.inr (band_top ⟨p,r.property.2.trans_lt q⟩)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
