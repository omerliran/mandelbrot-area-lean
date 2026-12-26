module

public import MandelbrotArea.MarkedJoinBasic
import Mathlib.Topology.Path
import Mathlib.Tactic.Linarith

/-!
# The open part and projection of a splice

An interior time of the splice belongs to a constituent's open part
or to the common endpoint. Projection preserves the time parametrization.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {M : Set ℂ} {γ η : C(I,ℂ)}

private lemma splice_value (q : γ 1 = η 0) (t : I) :
    splice γ η q t =
      if h : t.val ≤ 1 / 2 then γ ⟨2 * t.val,
        (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1,h⟩⟩
      else η ⟨2 * t.val - 1,unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le,t.2.2⟩⟩ :=
  Path.trans_apply (⟨γ,rfl,rfl⟩ : Path (γ 0) (γ 1)) (⟨η,q.symm,rfl⟩ : Path (γ 1) (η 1)) t

public theorem splice_avoids (v : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M)
    (w : ∀ t, t ≠ 0 → t ≠ 1 → η t ∉ M) (q : γ 1 = η 0) (k : γ 1 ∉ M) :
    ∀ t, t ≠ 0 → t ≠ 1 → splice γ η q t ∉ M := by
  have left (y : I) (a : y ≠ 0) : γ y ∉ M := by
    rcases eq_or_ne y 1 with rfl|b
    · exact k
    exact v y a b
  have right (y : I) (b : y ≠ 1) : η y ∉ M := by
    rcases eq_or_ne y 0 with rfl|a
    · exact q ▸ k
    exact w y a b
  intro t a b
  rw [splice_value]
  split
  · refine left _ fun e ↦ a (Subtype.ext ?_)
    have u := congrArg Subtype.val e
    change 2 * t.val = 0 at u
    change t.val = 0
    linarith only [u]
  refine right _ fun e ↦ b (Subtype.ext ?_)
  have u := congrArg Subtype.val e
  change 2 * t.val - 1 = 1 at u
  change t.val = 1
  linarith only [u]

public theorem project_splice (x : ℂ) (P : ℂ ≃ₜ ℂ) (j : ℕ) (q : γ 1 = η 0)
    (e : ((projectPath x P)^[j] γ) 1 = ((projectPath x P)^[j] η) 0) :
    (projectPath x P)^[j] (splice γ η q) =
      splice ((projectPath x P)^[j] γ) ((projectPath x P)^[j] η) e := by
  refine ContinuousMap.ext fun t ↦ ?_
  rw [project_iterate,splice_value,splice_value]
  split <;> rw [project_iterate]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
