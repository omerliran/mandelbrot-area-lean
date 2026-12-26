module

public import MandelbrotArea.RayFoldSafe
public import MandelbrotArea.RayFoldTravel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Join the detour to the two side paths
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
  {α : C(ℝ,ℂ)} {D₁ D₂ : C(ℂ,ℂ)} {A₀ A₁ : I × I → ℂ} {v : I} {w : ℝ → ℝ}
  {C₀ C₁ : ℝ × ℝ → ℂ} {ε : ℝ} {B₀ B₁ : C(Icc (0:ℝ) ε, C(I,ℂ))}
  {O : Set ℂ}
  {R R' : Row L → ℂ}

/-- Connect the ends of each transverse interval by going down one
edge, around the bypass and back along the other edge. -/
public theorem Panel.connect (h : Panel M S O L R) (t : 0 < δ) (q : δ < L)
    (W : C(Ico (0:ℝ) L,C(I,ℂ))) (l : ∀ s, W s 0 = R (stopAt t s,0))
    (r' : ∀ s, W s 1 = R (stopAt t s,1)) (p : ∀ s u, SafeRow M S O R s (W s u)) :
    ∃ F : C(Ico (0:ℝ) L,C(I,ℂ)), (∀ s, F s 0 = R (s,0)) ∧
      (∀ s, F s 1 = R (s,1)) ∧ ∀ s u, SafeRow M S O R s (F s u) := by
  obtain ⟨A,a,b',d⟩ := side_travel t q R h.proper.continuous 0
  obtain ⟨B,c,e,g⟩ := side_travel t q R h.proper.continuous 1
  obtain ⟨C,v⟩ := reverse_family B
  have j (s) : A s 1 = W s 0 := (b' s (stopAt t s) rfl).trans (l s).symm
  have k (s) : W s 1 = C s 0 := by
    rw [v,unitInterval.symm_zero,r',e s (stopAt t s) rfl]
  obtain ⟨D,m⟩ := splice_family A W j
  obtain ⟨F,f⟩ := splice_family D C (fun s => by rw [m,splice_one,k])
  refine ⟨F,?_,?_,?_⟩
  · intro s
    rw [f,splice_zero,m,splice_zero,a]
  · intro s
    rw [f,splice_one,v,unitInterval.symm_one,c]
  intro s u
  rw [f]
  apply splice_all (R := SafeRow M S O R s)
  · intro z
    rw [m]
    refine splice_all (R := SafeRow M S O R s) _ ?_ (p s) z
    intro i
    obtain ⟨r,b,y⟩ := d s i
    rw [b]
    exact h.side y 0 (by norm_num)
  · intro z
    rw [v]
    obtain ⟨r,b,y⟩ := g s (unitInterval.symm z)
    rw [b]
    exact h.side y 1 (by norm_num)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
