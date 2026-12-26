module

public import MandelbrotArea.SewStageBasic

/-!
# The directed walk of a recorded physical word
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℂ} {M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {ω : List C(I,ℂ)}

private theorem PhysicalWord.extend_steps {R : ℂ → ℂ → Prop} {y : ℂ} {n : ℕ}
    (v : PhysicalWord f p cL α a β b ω)
    (w : ∀ γ ∈ ω, R (γ 0) (γ 1)) (s : Steps R y n a) :
    Steps R y (n + ω.length) b := by
  induction v generalizing n with
  | nil => exact s
  | cons _ g _ _ ih =>
    have edge := w _ List.mem_cons_self
    rw [g.path_zero, g.path_one] at edge
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    exact ih (fun γ h => w γ (List.mem_cons_of_mem _ h)) (s.next edge)

public theorem PhysicalWord.steps {R : ℂ → ℂ → Prop}
    (v : PhysicalWord f p cL α a β b ω)
    (w : ∀ γ ∈ ω, R (γ 0) (γ 1)) :
    Steps R a ω.length b := by
  simpa only [Nat.zero_add] using v.extend_steps w .refl

public theorem PhysicalWord.walk (v : PhysicalWord f p cL α a β b ω) :
    Steps (wordEdge ω) a ω.length b :=
  v.steps fun γ h => ⟨γ, h, rfl, rfl⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
