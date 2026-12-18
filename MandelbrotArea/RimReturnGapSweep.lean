module

public import MandelbrotArea.RimReturnGapStep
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
# Sweeping all intermediate return radii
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

/-- The weights are charged only at strict record visits above the
lower cutoff and at the final crossing. -/
public theorem sweep {f w : ℕ → ℝ} (r : 0 < R) (k : 0 < K)
    (p : ∀ j, 0 ≤ w j)
    (h : ∀ {j d}, j < n → R < d → d ≤ 2*R → f j < d → (∀ i < j, d ≤ f i) →
      K*(d-f j) ≤ R*w j) :
    ∃ d, R ≤ d ∧ d ≤ 2*R ∧ (d = R ∨ ∀ i < n, d ≤ f i) ∧
      K*(2*R-d) ≤ R*∑ j ∈ Finset.range n, w j := by
  induction n with
  | zero =>
    exact ⟨2*R,by linarith only [r],le_rfl,Or.inr fun _ u ↦ by omega,by simp⟩
  | succ n ih =>
    obtain ⟨d,a,b,t,l⟩ := ih (fun j ↦ h (Nat.lt_succ_of_lt j))
    have E : K*(2*R-d) ≤ R*∑ j ∈ Finset.range (n+1), w j := by
      rw [Finset.sum_range_succ,mul_add]
      exact l.trans (le_add_of_nonneg_right (mul_nonneg r.le (p n)))
    rcases a.eq_or_lt with q|q
    · exact ⟨d,a,b,Or.inl q.symm,E⟩
    have v := t.resolve_left q.ne'
    by_cases e : f n < d
    · have P := h (Nat.lt_succ_self n) q b e v
      have M : max R (f n) ≤ d := max_le a e.le
      refine ⟨max R (f n),le_max_left _ _,M.trans b,?_,?_⟩
      · by_cases u : f n ≤ R
        · exact Or.inl (max_eq_left u)
        refine Or.inr (fun i N ↦ ?_)
        rcases (Nat.le_of_lt_succ N).eq_or_lt with w|w
        · subst i
          exact (max_eq_right (not_le.mp u).le).le
        exact M.trans (v _ w)
      rw [Finset.sum_range_succ]
      linarith only [l,P,mul_le_mul_of_nonneg_left (le_max_right R (f n)) k.le]
    refine ⟨d,a,b,Or.inr (fun i N ↦ ?_),E⟩
    rcases (Nat.le_of_lt_succ N).eq_or_lt with w|w
    · subst i;exact le_of_not_gt e
    exact v _ w

public theorem crossing {f w : ℕ → ℝ} (r : 0 < R) (k : 0 < K)
    (p : ∀ j, 0 ≤ w j) (e : f n ≤ R)
    (h : ∀ {j d}, j ≤ n → R < d → d ≤ 2*R → f j < d → (∀ i < j, d ≤ f i) →
      K*(d-f j) ≤ R*w j) :
    K ≤ ∑ j ∈ Finset.range (n+1), w j := by
  obtain ⟨d,a,_,t,l⟩ := sweep (f:=f) (n:=n+1) r k p
    (fun j ↦ h (Nat.le_of_lt_succ j))
  have H : d = R := t.elim id (fun z ↦ le_antisymm ((z n (Nat.lt_succ_self _)).trans e) a)
  apply le_of_mul_le_mul_left _ r
  rw [H] at l
  linarith only [l]

/-- This test of derivative mass is uniform over the initial point,
the duration and all sufficiently small radii. -/
public theorem entered (s : InfiniteReturns c) (a : Missing c) (k : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R n x} {w : ℕ → ℝ}, 0 < R → R < δ →
      dist x c ≤ R^2 → ‖(quad c)^[n] x‖ ≤ R → (∀ j, 0 ≤ w j) →
      (∀ j ≤ n, ‖(quad c)^[j] x‖ < 2*R → (∀ i < j, R < ‖(quad c)^[i] x‖) →
        Real.sqrt (R*‖mulAt c x j‖) ≤ w j) →
      K ≤ ∑ j ∈ Finset.range (n+1), w j := by
  obtain ⟨δ,p,H⟩ := gain s a k
  refine ⟨δ,p,?_⟩
  intro R n x w r l b t v Y
  apply crossing (f:=fun i ↦ ‖(quad c)^[i] x‖) r k v t
  intro j d m z E B F
  exact (H r l z.le E b B F).trans (mul_le_mul_of_nonneg_left
    (Y j m (B.trans_le E) (fun i V ↦ z.trans_le (F i V))) r.le)

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
