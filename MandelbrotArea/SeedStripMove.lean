module

public import MandelbrotArea.SeedStripTranslate
public import MandelbrotArea.SeedStripRotate

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Move the endpoint to infinity with the prescribed orientation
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

/-- Carry the far end of the segment to the image of infinity and
normalize its germ. The map is unchanged outside the chosen region. -/
public theorem send_to_pole (o : IsOpen U) (c : IsPreconnected U) (i : (0:ℂ) ∈ U)
    (p : ‖a‖ = 1) (q : z + a * (L:ℂ) ∈ U) :
    ∃ T : ℂ ≃ₜ ℂ, T (L:ℂ) = 0 ∧ (∀ᶠ x in 𝓝 (L:ℂ), T x = x - L) ∧
      ∀ x, (T x ∈ U ↔ z + a*x ∈ U) ∧ (T x ∉ U → T x = z + a*x) := by
  have nz : a ≠ 0 := norm_ne_zero_iff.mp (p.symm ▸ one_ne_zero)
  let A := (Homeomorph.mulLeft₀ a nz).trans (Homeomorph.addLeft z)
  have aa (x) : A x = z + a*x := rfl
  obtain ⟨T,t,b'⟩ := germ_move o c q i
  obtain ⟨Q,h,d⟩ := germ_turn (a := a⁻¹) o i (by simp [p])
  have u : T (A L) = 0 := by simpa [aa] using b'.self_of_nhds
  have j : Q 0 = 0 := by simpa using d.self_of_nhds
  let F := T.trans Q
  have fix : EqOn F id Uᶜ := by
    intro x w
    exact (congrArg Q (t w)).trans (h w)
  refine ⟨A.trans F,(congrArg Q u).trans j,?_,?_⟩
  · have ct : Tendsto (fun y => T (A y)) (𝓝 (L:ℂ)) (𝓝 0) := by
      rw [← u]
      exact (T.continuous.comp A.continuous).tendsto _
    filter_upwards [(A.continuous.tendsto (L:ℂ)).eventually b',ct.eventually d] with y e m
    change Q (T (A y)) = y-L
    rw [m,e,zero_add,aa,add_sub_add_left_eq_sub,← mul_sub,inv_mul_cancel_left₀ nz]
  intro x
  have rev (y : ℂ) (b : F y ∉ U) : F y = y := F.injective (fix b)
  refine ⟨?_,rev (A x)⟩
  change F (A x) ∈ U ↔ A x ∈ U
  constructor
  · intro y
    by_contra l
    rw [show F (A x) = A x from fix l] at y
    exact l y
  intro y
  by_contra l
  apply l
  rwa [rev _ l]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
