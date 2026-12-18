module

public import MandelbrotArea.SurgeryLiftWidth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Identifying the parameter or derivative boundary met by a lifted return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Terminal

variable {K T W D : Set ℂ} {q : ℕ} {η : ℝ}


@[expose] public def room (c : ℂ) (η : ℝ) (n : ℕ) (B : ℝ) :=
  ball c η ∩ {x | ‖dyn x n‖ < B}

public lemma dyn_continuous (n : ℕ) : Continuous (fun z ↦ dyn z n) :=
  continuous_iff_continuousAt.mpr fun z ↦ (Visits.dyn_analytic z n).continuousAt

public lemma room_open : IsOpen (room c η n B) :=
  isOpen_ball.inter (isOpen_lt (dyn_continuous n).norm continuous_const)

public lemma Passage.rim (h : Passage c q S m K L E) (l : 0 < L)
    (a : x ∈ E) (t : z ∈ Kᶜ) (d : dist c x = L * dist x z) :
    0 < dist c x ∧ z ∈ closure K := by
  have p := dist_pos.mpr (show x ≠ z by rintro rfl; exact t (h.parameters a))
  have k := d.symm ▸ mul_pos l p
  refine ⟨k,closure_mono (h.width x a) ?_⟩
  rw [closure_ball _ (div_pos k l).ne',mem_closedBall,d,mul_div_cancel_left₀ _ l.ne',dist_comm]

public lemma Passage.wall (h : Passage c q S m (room c η n B) L E) (l : 0 < L)
    (a : x ∈ E) (t : z ∈ (room c η n B)ᶜ) (d : dist c x = L * dist x z) :
    0 < dist c x ∧ dist z c ≤ η ∧ ‖dyn z n‖ ≤ B ∧ (dist z c = η ∨ ‖dyn z n‖ = B) := by
  obtain ⟨p,k⟩ := h.rim l a t d
  have v := closure_minimal (show room c η n B ⊆ closedBall c η ∩ {x | ‖dyn x n‖ ≤ B}
    from fun x m ↦ ⟨ball_subset_closedBall m.1,(show ‖dyn x n‖ < B from m.2).le⟩)
    (isClosed_closedBall.inter (isClosed_le (dyn_continuous n).norm continuous_const)) k
  have e := mem_closedBall.mp v.1
  have y : ‖dyn z n‖ ≤ B := v.2
  refine ⟨p,e,y,or_iff_not_imp_left.mpr fun g ↦ ?_⟩
  by_contra i
  exact t ⟨mem_ball.mpr (lt_of_le_of_ne e g),lt_of_le_of_ne y i⟩

end Terminal

end
end MandelbrotArea.Periods.Surgery
