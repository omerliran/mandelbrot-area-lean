module

public import MandelbrotArea.RayFoldSafe
public import MandelbrotArea.RayFoldLimit
public import MandelbrotArea.RayFoldPosition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Stop each replacement at the local detour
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

/-- Use the bypass at the smaller of the given level and a fixed
short radius. This keeps the whole of each bypass inside O. -/
public theorem Taper.local_paths (h : Taper C₀ L O w)
    (v : RayChart M α L C₀) (b' : Bypass M α C₀ ε B₀)
    (p : 0 < ε) (q : ε < L) (o : IsOpen O) (y : α 0 ∈ O) :
    ∃ δ, ∃ t : 0 < δ, δ < L ∧ ∃ W : C(Ico (0:ℝ) L,C(I,ℂ)),
      (∀ s, W s 0 = C₀ (rowPos w (stopAt t s,0))) ∧
      (∀ s, W s 1 = C₀ (rowPos w (stopAt t s,1))) ∧
      ∀ s u, SafeRow M (slit α) O (C₀ ∘ rowPos w) s (W s u) := by
  obtain ⟨δ,t,d,eq,a⟩ := b'.limit p h o y
  let g (s : Ico (0:ℝ) L) : Icc (0:ℝ) ε :=
    ⟨min s.val δ,le_min s.property.1 t.le,(min_le_right _ _).trans d.le⟩
  have c : Continuous g := (continuous_subtype_val.min continuous_const).subtype_mk _
  let W := B₀.comp (⟨g,c⟩ : C(Ico (0:ℝ) L,Icc (0:ℝ) ε))
  have f (s : Ico (0:ℝ) L) : w (min s.val δ) = min s.val δ :=
    eq _ ⟨(g s).property.1,min_le_right _ _⟩
  refine ⟨δ,t,d.trans q,W,?_,?_,?_⟩
  · intro s
    change B₀ (g s) 0 = _
    rw [b'.left]
    simp [g,rowPos,stopAt,f]
  · intro s
    change B₀ (g s) 1 = _
    rw [b'.right]
    norm_num [g,rowPos,stopAt,f]
  intro s u
  refine ⟨a (g s) (min_le_right _ _) u,?_,fun r => b'.free (g s) (lt_min r t) u⟩
  intro e
  have l : (g s).val = 0 := by simp [g,e,t.le]
  rw [comp_apply,h.tip (z := (s,0)) e,v.start]
  exact b'.zero _ l _

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
