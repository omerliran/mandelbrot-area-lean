module

public import MandelbrotArea.RayStripAll

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Repair an opposite-sign lift without winding numbers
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

/-- When the lift ends on the opposite sign, the initial mark must
be zero. Use a vertical path in the opposite chart, then the negative
of the first path. Only this vertical segment crosses the old slit
after projection. -/
public theorem RayChart.repair (v : RayChart M α L C₀)
    (p : 0 < ε) (q : ε < L)
    (l : ∀ r, B₁ r 0 = C₀ (r.val,-r.val))
    (r' : ∀ r, B₁ r 1 = -C₀ (r.val,r.val))
    (z : ∀ r, r.val = 0 → ∀ t, B₁ r t = α 0)
    (g : ∀ r, 0 < r.val → ∀ t, B₁ r t ∉ M ∧ B₁ r t ∉ slit α)
    (j : ∀ r, 0 < r.val → ∀ t, -(B₁ r t) ∉ M ∧ -(B₁ r t) ∉ slit α)
    (o : ∀ y ∈ C₀ '' band L, -y ∉ M ∧ -y ∉ slit α) :
    ∃ B₀, Bypass M α C₀ ε B₀ := by
  have a : -α 0 = α 0 := by
    let r₀ : Icc (0:ℝ) ε := ⟨0,le_rfl,p.le⟩
    have h := (r' r₀).symm.trans (z r₀ rfl 1)
    change -C₀ (0,0) = α 0 at h
    rwa [v.start] at h
  obtain ⟨W,c,d,k,y⟩ := v.vertical q
  have e (r) : B₁ r 1 = (-W) r 0 := by
    change B₁ r 1 = -(W r 0)
    rw [r',c]
  obtain ⟨U,u⟩ := splice_family B₁ (-W) e
  have f (r) : U r 1 = (-B₁) r 0 := by
    rw [u,splice_one]
    change -(W r 1) = -(B₁ r 0)
    rw [l,d]
  obtain ⟨V,b⟩ := splice_family U (-B₁) f
  refine ⟨V,?_,?_,?_,?_⟩
  · intro r
    rw [b,splice_zero,u,splice_zero,l]
  · intro r
    rw [b,splice_one]
    change -(B₁ r 1) = _
    rw [r',neg_neg]
  · intro r t h
    rw [b]
    apply splice_all (R := fun x => x = α 0)
    · rw [u]
      apply splice_all (R := fun x => x = α 0) _ (z r t)
      intro s
      exact (congrArg Neg.neg (k r t s)).trans a
    exact fun s => (congrArg Neg.neg (z r t s)).trans a
  · intro r t h
    rw [b]
    let R := fun x => x ∉ M ∧ x ∉ slit α
    refine splice_all (R := R) _ ?_ (j r t) h
    rw [u]
    exact fun s => splice_all (R := R) _ (g r t) (fun l => o _ (y r t l)) s

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
