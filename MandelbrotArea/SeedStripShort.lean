module

public import MandelbrotArea.SeedStripBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Choose an arbitrarily short segment in the inverted exterior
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

/-- A straight segment starting at an inverted mark, with a small
square missing every other mark. The far endpoint need only be in
the component of the inverted infinity. -/
public theorem short_segment (a₀ : ℝ) (f : M.Finite) (a z : ℂ)
    (p : ∀ᶠ t : ℝ in 𝓝[>] 0, z + a * (t:ℂ) ∈ U) :
    ∃ L : ℝ, 0 < L ∧ a₀ < L⁻¹ ∧
      (∀ t ∈ Ioc (0:ℝ) L, z + a * (t:ℂ) ∈ U) ∧
      ∀ y ∈ M, dist y z < 2*L → y = z := by
  have e : z ∉ M \ {z} := fun h => h.2 rfl
  obtain ⟨r,b',d⟩ := Metric.mem_nhds_iff.mp (f.sdiff.isClosed.isOpen_compl.mem_nhds e)
  obtain ⟨q,g,t⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp p
  have u : ∀ᶠ L : ℝ in 𝓝[>] 0, L < r/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos b'))
  obtain ⟨L,k,m,w⟩ := ((tendsto_inv_nhdsGT_zero.eventually_gt_atTop a₀).and
    (u.and (Ioc_mem_nhdsGT g))).exists
  refine ⟨L,w.1,k,fun _ j => t ⟨j.1,j.2.trans w.2⟩,?_⟩
  intro y r' s
  by_contra l
  exact d (Metric.mem_ball.mpr (s.trans (by linarith only [m]))) ⟨r',l⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
