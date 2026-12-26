module

public import MandelbrotArea.SeedStripMap
public import MandelbrotArea.SeedStripTime

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# A charted ray avoiding the chosen diagram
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

/-- The segment in inverted coordinates gives the entire ray,
including its exact tail. The prescribed diagram is missed away
from the initial endpoint. -/
public theorem Positioned.seed (h : Positioned M K a₀ L T₀) :
    ∃ α : C(ℝ,ℂ), FromMark M α ∧ RayChart M α L (seedMap a₀ T₀) ∧
      (∀ᶠ t : ℝ in atTop, α t = -(t:ℂ)) ∧ InjOn α (Ici 0) ∧ Disjoint K (slit α) := by
  obtain ⟨c,e,r,f⟩ := h.time
  have y (t) (p : 0 < t) : seedTime a₀ L t ∈ Ioo 0 L := by
    rw [← r]
    exact ⟨t,p,rfl⟩
  have a : insert (0,0) (band L) ⊆ {(L,0)}ᶜ := by
    rintro z (b'|b') (q : z = (L,0))
    · exact h.pos.ne (congrArg Prod.fst (b'.symm.trans q))
    · exact b'.1.2.ne (congrArg Prod.fst q)
  have co := h.cont.mono a
  have s : Continuous (seedLine a₀ L T₀) := by
    have t : Continuous (fun z : ℝ => seedTime a₀ L (max z 0)) :=
      c.comp_continuous (continuous_id.max continuous_const) (fun _ => le_max_right _ _)
    refine co.comp_continuous (t.prodMk continuous_const) ?_
    intro u
    rcases le_or_gt u 0 with u'|u'
    · simp [max_eq_right u',e]
    rw [show max u (0:ℝ) = u from max_eq_left u'.le]
    exact Or.inr (band_axis (y _ u'))
  let α : C(ℝ,ℂ) := ⟨seedLine a₀ L T₀,s⟩
  have init : α 0 = seedMap a₀ T₀ (0,0) := by simp [α,seedLine,e]
  have lineAt (t) (p : 0 ≤ t) : α t = seedMap a₀ T₀ (seedTime a₀ L t,0) := by
    simp [α,seedLine,max_eq_left p]
  have free : MapsTo (seedMap a₀ T₀) (band L) Mᶜ := by
    rintro ⟨y,u⟩ ⟨k,l⟩
    have i : y ∈ Ioo 0 L := k
    exact h.clear (y,u) (fun b => i.1.ne' (congrArg Prod.fst b))
      ((abs_of_pos i.1).trans_lt i.2) (abs_lt.mpr l)
  refine ⟨α,⟨?_,?_⟩,⟨h.pos,co,init.symm,h.escape,free,(seed_inj a₀ T₀).injOn,
    fun _ u o => h.region u o,seedTime a₀ L,c,e,r,fun _ t => (lineAt _ t.le).symm⟩,h.tail,?_,?_⟩
  · simpa [init,seedMap] using h.tip
  · intro t p
    rw [lineAt _ p.le]
    exact free (band_axis (y t p))
  · intro i p j q d
    rw [lineAt i p,lineAt j q] at d
    exact f.injOn p q (congrArg Prod.fst (seed_inj _ _ d))
  · rw [disjoint_left]
    rintro _ k ⟨t,p,rfl⟩
    rw [lineAt t (show 0 < t from p).le] at k
    exact h.avoid _ (y t p) k

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
