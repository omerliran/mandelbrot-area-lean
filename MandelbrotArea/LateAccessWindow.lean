module

public import MandelbrotArea.LateAccessSlits
public import MandelbrotArea.LateAccessSequence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Every sufficiently late window gives disjoint rays at all labels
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

/-- Every sufficiently late window of p successive primary lifts of
one simple seed gives p disjoint rays with all the required starts. -/
public theorem Rays.window (h : Rays m x P β) (a : InjOn (β 0) (Ici 0))
    (v : Push m x D P) (w : Cycles m x P) (e : Expires m x P) :
    ∀ᶠ i in atTop, Slits m x β i := by
  have eq : ∀ᶠ i in atTop, ∀ d ∈ Ioc 0 m, meetings (β i) (β (d+i)) = ∅ :=
    (eventually_all_finite (finite_Ioc 0 m)).mpr fun d t => h.apart v w e t.1 t.2
  obtain ⟨N,p⟩ := eventually_atTop.mp eq
  filter_upwards [eventually_ge_atTop N] with i y
  refine ⟨fun _ _ => h.marked _,fun _ _ => h.simple a _,fun _ _ => h.escape _,
    fun _ k => h.all w i k,?_⟩
  intro l j d q
  have r := p (l+i) (by omega) (j-l) (show j-l ∈ Ioc 0 m from ⟨by omega,by omega⟩)
  rwa [show j-l+(l+i) = j+i by omega] at r

public theorem MarkedBlock.slits (h : MarkedBlock r b m n x ψ φ s G k P)
    (v : FromMark (labels m x) a₁) (s₀ : ∀ᶠ t : ℝ in atTop, a₁ t = -(t:ℂ))
    (a : InjOn a₁ (Ici 0)) :
    ∃ β : ℕ → C(ℝ,ℂ), Rays m x P β ∧ β 0 = a₁ ∧ ∀ᶠ i in atTop, Slits m x β i := by
  obtain ⟨β,u,t⟩ := h.cycle.rays h.pos v s₀
  exact ⟨β,u,t,u.window (t.symm ▸ a) h.push h.cycle h.life⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
