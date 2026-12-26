module

public import MandelbrotArea.SeedStripCone
public import MandelbrotArea.SeedStripDirection

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# A short straight segment at a radial mark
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

/-- In a radial coordinate, a component touching the mark
contains a short straight segment based at the mark. -/
public theorem RadialAt.segment (h : RadialAt K z) (o : IsClosed K)
    (i : (0:ℂ) ∉ K) (v : z ∈ K)
    (p : z ∈ closure (connectedComponentIn Kᶜ (0:ℂ))) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, z + d*(t:ℂ) ∈
      connectedComponentIn Kᶜ (0:ℂ) := by
  obtain ⟨f,g,w,δ,a,b',hf,e,j,c,l⟩ := h
  let U := connectedComponentIn Kᶜ (0:ℂ)
  have s : U ⊆ Kᶜ := connectedComponentIn_subset _ _
  have g0 : g 0 = z := e ▸ j.self_of_nhds
  have m : ∀ᶠ x in 𝓝 z, f x ∈ ball (0:ℂ) δ :=
    hf.continuousAt.eventually (isOpen_ball.mem_nhds (e.symm ▸ mem_ball_self b'))
  obtain ⟨y,⟨q,r'⟩,t⟩ := mem_closure_iff_nhds.mp p _ (j.and m)
  have u : g (f y) ∈ U := by rwa [q]
  have nz : f y ≠ 0 := by
    intro eq
    apply s u
    rwa [eq,g0]
  have co : ContinuousAt g (f y) := c.continuousAt (isOpen_ball.mem_nhds r')
  let B := ball (0:ℂ) δ ∩ g ⁻¹' U
  have ne : B ∈ 𝓝 (f y) := inter_mem (isOpen_ball.mem_nhds r')
    (co.preimage_mem_nhds (o.isOpen_compl.connectedComponentIn.mem_nhds u))
  obtain ⟨d,nd,ed⟩ := straight_after_slope hf a e nz ne
  have dj : Tendsto (fun t : ℝ => z + d*(t:ℂ)) (𝓝[>] 0) (𝓝 z) := by
    have cc : Continuous (fun t : ℝ => z + d*(t:ℂ)) := by fun_prop
    simpa using cc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  refine ⟨d,nd,?_⟩
  filter_upwards [ed,dj.eventually j] with t ht eq
  obtain ⟨s,q,x,a,b⟩ := ht
  rw [← eq,b]
  exact stay_radius i c l a.1 a.2 q

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
