module

public import MandelbrotArea.RayStripAxis
public import MandelbrotArea.RayStripSquare
public import MandelbrotArea.RayStripRegion
public import MandelbrotArea.RayStripSign

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lift the entire strip along the prescribed next ray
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

/-- There is a chart over the entire given next ray. Match the
branch at one positive point, use the constant sign along the
open axis and then take the limit at the marked end. -/
public theorem Rays.chart (v : Rays m x P β) (w : Cycles m x P)
    (p : 0 < m) (h : RayChart (labels m x) (β i) L C₀) :
    ∃ C₁, RayChart (labels m x) (β (i+1)) L C₁ ∧
      ∀ y ∈ insert (0,0) (band L), (P ∘ quad x) (C₁ y) = C₀ y := by
  obtain ⟨θ,ct,zero,ran,u⟩ := h.line
  have mid (t) (q : 0 < t) : (θ t,0) ∈ band L :=
    band_axis (ran ▸ mem_image_of_mem θ (show t ∈ Ioi 0 from q) : θ t ∈ Ioo 0 L)
  have eq (t) (q : 0 < t) : (P ∘ quad x) (β (i+1) t) = C₀ (θ t,0) :=
    (v.lift i t q.le).trans (u t q).symm
  obtain ⟨C₁,c,a,e⟩ := band_lift h w p (mid 1 one_pos) (eq 1 one_pos)
  have co : ContinuousOn (fun t => C₁ (θ t,0)) (Ici 0) := by
    refine c.comp (ct.prodMk continuousOn_const) ?_
    intro t q
    rcases (show 0 ≤ t from q).eq_or_lt with b'|b'
    · subst t
      simp [zero]
    exact Or.inr (mid t b')
  have ne (t) (q : 0 < t) : β (i+1) t ≠ 0 :=
    fun y => (v.marked _).avoid _ q ⟨0,Nat.zero_le _,y.symm⟩
  have t : EqOn (fun t => C₁ (θ t,0)) (β (i+1)) (Ioi 0) := by
    refine (pushed_sign isPreconnected_Ioi (co.mono Ioi_subset_Ici_self)
      (β (i+1)).continuous.continuousOn
      (fun t q => (e _ (Or.inr (mid _ q))).trans (eq _ q).symm) ne).resolve_right ?_
    intro neg
    exact ne 1 one_pos (neg_eq_self.mp ((neg (show (1:ℝ) ∈ Ioi 0 from one_pos)).symm.trans a))
  have t' := t.of_subset_closure co (β (i+1)).continuous.continuousOn Ioi_subset_Ici_self
    (by rw [closure_Ioi])
  have start : C₁ (0,0) = β (i+1) 0 := by
    simpa [zero] using t' (show (0:ℝ) ∈ Ici 0 from le_rfl)
  refine ⟨C₁,⟨h.pos,c,start,h.lift_escape e,?_,?_,h.lift_region w p c e,
    θ,ct,zero,ran,fun _ b' => t b'⟩,e⟩
  · intro y q b'
    apply h.free q
    rw [← e _ (Or.inr q)]
    exact w.maps b'
  intro y q z r' b'
  apply h.inj q r'
  rw [← e _ (Or.inr q),← e _ (Or.inr r'),b']

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
