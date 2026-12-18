module

public import MandelbrotArea.RimReturnGapSignDiagonal
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Descent through uniformly many different signs of a single marked inverse
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

namespace SignCross
open Rescaling Rescaling.Span Coupled
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma first (h : critical i a = (quad a)^[i] (Y a)) (u : Y a ≠ a) :
    ∃ j < i, critical j a = -(quad a)^[j] (Y a) := by
  induction i with
  | zero =>
    rw [critical_eq,iterate_zero_apply,iterate_zero_apply] at h
    exact (u h.symm).elim
  | succ i ih =>
    rw [critical_eq,iterate_succ_apply',iterate_succ_apply',quad,quad,← critical_eq] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel h) with e|e
    · obtain ⟨j,l,o⟩ := ih e
      exact ⟨j,by omega,o⟩
    exact ⟨i,by omega,e⟩

@[expose] public def Sign (c : ℂ) (r : ℝ) (Y : ℂ → ℂ) (i : ℕ) :=
  ∃ a ∈ closedBall c r, critical i a = -(quad a)^[i] (Y a)

public lemma chain (w : ∀ x ∈ closedBall c r, Y x ≠ x)
    (p : 0 < D) (F : ∀ {a : ℂ} {i : ℕ}, i < k → dist a c + D ≤ r →
      critical (i+1) a = (quad a)^[i+1] (Y a) →
      ∃ x ∈ ball c (dist a c+D), critical i x = (quad x)^[i] (Y x))
    (m : ℕ) (l : i ≤ k) (u : dist a c + m*D ≤ r) (e : critical i a = (quad a)^[i] (Y a)) :
    ∃ I : Finset ℕ, I.card = m ∧ ∀ j ∈ I, j < i ∧ Sign c r Y j := by
  induction m generalizing i a with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at u
    have T := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) p.le
    obtain ⟨j,b,V⟩ := first e (w _ (mem_closedBall.mpr (by linarith only [p,u,T])))
    obtain ⟨x,y,z⟩ := F (a:=a) (b.trans_le l) (by linarith only [u,T]) (by
      rw [critical_eq,iterate_succ_apply',iterate_succ_apply',← critical_eq,V,quad,quad,neg_sq])
    obtain ⟨I,t,Q⟩ := ih (b.le.trans l) (by linarith only [mem_ball.mp y,u]) z
    refine ⟨insert j I,?_,?_⟩
    · rw [Finset.card_insert_of_notMem (fun h ↦ (Q j h).1.ne rfl),t]
    intro x h
    rcases Finset.mem_insert.mp h with rfl|a
    · exact ⟨b,_,mem_closedBall.mpr (by linarith only [u,p,T]),V⟩
    exact ⟨(Q _ a).1.trans b,(Q _ a).2⟩

end SignCross

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
