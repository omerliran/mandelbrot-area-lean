module

public import MandelbrotArea.SlitFoldReverse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Paste the compact middle to the two endpoint homotopies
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

/-- A continuous interpolation of both paths on the two short tails
can be pasted to a filling on the closed middle rectangle. -/
public theorem same_from_middle (d : C(ℂ,ℂ)) (k : MapsTo d Mᶜ Mᶜ)
    (l : InitialBridge M γ η v A₀) (r' : FinalBridge M γ η w A₁) (h : v < w)
    {B' : I × I → ℂ} (f : Continuous B') (g : ∀ z, B' z ∉ M)
    (a : ∀ t ∈ Icc v w, B' (0,t) = d (γ t) ∧ B' (1,t) = d (η t))
    (b' : ∀ s, B' (s,v) = d (A₀ (s,v)) ∧ B' (s,w) = d (A₁ (s,w))) :
    Same M (d.comp γ) (d.comp η) := by
  let left (z : I × I) := d (A₀ (z.1,min z.2 v))
  let right (z : I × I) := d (A₁ (z.1,max z.2 w))
  have cl : Continuous left := d.continuous.comp (l.cont.comp_continuous
    (continuous_fst.prodMk (continuous_snd.min continuous_const))
    (fun z => ⟨mem_univ _,min_le_right _ _⟩))
  have cr : Continuous right := d.continuous.comp (r'.cont.comp_continuous
    (continuous_fst.prodMk (continuous_snd.max continuous_const))
    (fun z => ⟨mem_univ _,le_max_right _ _⟩))
  let F (z : I × I) := if z.2 ≤ v then left z else if w ≤ z.2 then right z else B' z
  have cF : Continuous F := by
    refine Continuous.if_le cl (Continuous.if_le cr f continuous_const continuous_snd ?_)
      continuous_snd continuous_const ?_
    · rintro ⟨s,t⟩ (e : w = t)
      subst t
      simpa [right] using (b' s).2.symm
    · rintro ⟨s,t⟩ (e : t = v)
      subst t
      simpa [left,h.not_ge] using (b' s).1.symm
  have leq (s t : I) (p : t ≤ v) : F (s,t) = d (A₀ (s,t)) := by
    simp [F,p,left]
  have req (s t : I) (p : w ≤ t) : F (s,t) = d (A₁ (s,t)) := by
    simp [F,p,(h.trans_le p).not_ge,right]
  have meq (s t : I) (p : ¬t ≤ v) (q : ¬w ≤ t) : F (s,t) = B' (s,t) := by
    simp [F,p,q]
  refine same_square F cF ?_ ?_ ?_ ?_ ?_
  · intro t
    by_cases p : t ≤ v
    · rw [leq _ _ p,l.zero _ p]; rfl
    by_cases q : w ≤ t
    · rw [req _ _ q,r'.zero _ q]; rfl
    rw [meq _ _ p q]
    exact (a t ⟨le_of_not_ge p,le_of_not_ge q⟩).1
  · intro t
    by_cases p : t ≤ v
    · rw [leq _ _ p,l.one _ p]; rfl
    by_cases q : w ≤ t
    · rw [req _ _ q,r'.one _ q]; rfl
    rw [meq _ _ p q]
    exact (a t ⟨le_of_not_ge p,le_of_not_ge q⟩).2
  · intro s
    rw [leq _ _ unitInterval.nonneg',l.endpt]
    rfl
  · intro s
    rw [req _ _ unitInterval.le_one',r'.endpt]
    rfl
  · rintro ⟨s,t⟩ y z
    by_cases p : t ≤ v
    · rw [leq _ _ p]; exact k (l.avoid _ _ y p)
    by_cases q : w ≤ t
    · rw [req _ _ q]; exact k (r'.avoid _ _ z q)
    rw [meq _ _ p q]
    exact g _

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
