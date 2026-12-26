module

public import MandelbrotArea.PrimaryMotionBasic
import MandelbrotArea.MovingRadius
import MandelbrotArea.PrimaryMotionProjection
import MandelbrotArea.PrimaryLiftMove
import MandelbrotArea.PrimaryLiftSame

/-!
# Independence of the push in a disk containing just the central label
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n : ℕ} {c z : ℂ} {D : Set ℂ} {P Q : ℂ ≃ₜ ℂ} {γ η : C(I,ℂ)}

public theorem Pocket.push (h : Pocket m c D) : ∃ P, Push m c D P := by
  obtain ⟨P,a,b⟩ := compact_move h.round.opened h.round.connected h.value h.zero
  exact ⟨P,a,b⟩

private lemma Pocket.only_zero (h : Pocket m c D) (y : z ∈ labels m c) (b : z ∈ D) : z = 0 := by
  obtain ⟨i,q,rfl⟩ := y
  rcases Nat.eq_zero_or_pos i with rfl | p
  · rfl
  exact (h.avoids i p q b).elim

/-- The quotient of two pushes fixes zero. Conjugate it by a chart
centered there and contract it without moving any of the other labels. -/
private lemma Pocket.change_projection (h : Pocket m c D) (a : Push m c D P)
    (d : Push m c D Q) (g : Horizontal (labels m c) (projectPath c P η)) :
    Same (labels m c) (projectPath c P η) (projectPath c Q η) := by
  obtain ⟨ψ,b⟩ := h.round
  obtain ⟨z,f,y⟩ := b.bij.surjOn h.zero
  obtain ⟨χ,b₀,o,_⟩ := ReturnJet.rebase b f
  exact push_projection b₀ (o.trans y) (fun _ a b => h.only_zero a b) a d g

private lemma Pocket.change_chain (h : Pocket m c D) (a : Push m c D P) (d : Push m c D Q)
    (w : Pulls m c P γ n η) : Pulls m c Q γ n η := by
  induction w with
  | zero => exact .zero
  | step _ y ih =>
    obtain ⟨ρ,g,k⟩ := y.lift
    have z := h.change_projection a d (k.symm.horizontal y.start)
    exact ih.step ⟨y.start,y.finish,ρ,g,z.symm.trans k⟩

/-- Changing the compactly supported push preserves each chain length,
so every starting path retains the same lifetime threshold. -/
public theorem Pocket.expires_iff (h : Pocket m c D) (a : Push m c D P) (d : Push m c D Q) :
    Expires m c P ↔ Expires m c Q := by
  constructor
  · intro e γ v
    filter_upwards [e v] with n t η w
    exact t (h.change_chain d a w)
  intro e γ v
  filter_upwards [e v] with n t η w
  exact t (h.change_chain a d w)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
