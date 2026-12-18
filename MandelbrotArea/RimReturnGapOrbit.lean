module

public import MandelbrotArea.RimReturnGapRatio
public import MandelbrotArea.LandingCrowding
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
# A bound for recurrence within a single weighted orbit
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

public lemma record (a : Flat c) (j : ℤ) (b : ‖a.mark (j-n)‖ ≤ R) :
    ∃ k ≤ n, ‖a.mark (j-k)‖ ≤ R ∧
      ∀ i ≤ n, ‖a.mark (j-k)‖ ≤ ‖a.mark (j-i)‖ := by
  obtain ⟨k,t,q⟩ := (Finset.range (n+1)).exists_min_image
    (fun i ↦ ‖a.mark (j-i)‖) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
  exact ⟨k,Nat.le_of_lt_succ (Finset.mem_range.mp t),
    (q n (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans b,
    fun i m ↦ q i (Finset.mem_range.mpr (Nat.lt_succ_of_le m))⟩

public lemma guarded (a : Flat c) (j : ℤ)
    (p : ∀ i : ℕ, i ≤ n → ‖a.mark (j-n)‖ ≤ ‖a.mark (j-i)‖) :
    Guarded c (a.mark (j-n+1)) n := by
  intro i l
  have h := a.action (j-n+1) i
  rw [show (quad c)^[i+1] (a.mark (j-n+1)) = quad c (a.mark (j-n+1+i)) by
    rw [iterate_succ_apply',← h];rfl]
  have D : dist (quad c (a.mark (j-n+1+i))) c = ‖a.mark (j-n+1+i)‖^2 := by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  have E : dist (a.mark (j-n+1)) c = ‖a.mark (j-n)‖^2 := by
    rw [a.moves,quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  rw [D,E,← dist_pos,D]
  have t := p (n-(i+1)) (by omega)
  rw [show j-↑(n-(i+1)) = j-n+1+i by omega] at t
  exact ⟨pow_le_pow_left₀ (norm_nonneg _) t 2,
    sq_pos_of_pos (a.positive_of _ (a.positive _))⟩

public theorem revisit (a : Flat c) (s : InfiniteReturns c) (j : ℤ)
    (b : ‖a.mark (j-n)‖ ≤ R) (u : R < ‖a.mark j‖) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧
       ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ ‖a.mark (j-m)‖ ≤ R ∧
        dist (a.mark (j-k+1)) (a.mark (j+1)) * a.weight j ≤
          48*price* a.weight (j-m) := by
  obtain ⟨m,h,t,w⟩ := record a j b
  have g : 0 < m := by
    by_contra! z
    rw [show m = 0 by omega] at t
    simp only [Nat.cast_zero,sub_zero] at t
    exact u.not_ge t
  have y := guarded a j (fun i v ↦ w i (v.trans h))
  have P := a.action (j-m+1) m
  unfold point at P
  rw [show j-(m:ℤ)+1+m=j+1 by omega] at P
  obtain ⟨i,l,o⟩ := (Finset.range m).exists_min_image
    (fun i ↦ dist ((quad c)^[i] (a.mark (j-m+1))) (a.mark (j+1)))
    (Finset.nonempty_range_iff.mpr g.ne')
  have v := Finset.mem_range.mp l
  have p := ratio (no_short s m) y
    (fun i' b' ↦ by rw [P]; exact o i' (Finset.mem_range.mpr b')) g le_rfl
  rw [P] at p
  have F := a.action (j-m+1) i
  unfold point at F
  rw [show j-(m:ℤ)+1+i = j-↑(m-i)+1 by omega] at F
  rw [F] at p
  have q := a.product (j-m) m
  rw [sub_add_cancel] at q
  have d : dist (a.mark (j-m+1)) (a.mark (j+1)) ≤ 4 := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [a.bounded s (j-m+1),a.bounded s (j+1)])
  refine ⟨m-i,by omega,by omega,m,g,h,t,?_⟩
  have L := price_pos
  rw [q]
  linarith only [mul_le_mul_of_nonneg_right p (a.positive j).le,
    mul_le_mul_of_nonneg_left d (show 0 ≤ price*‖mulAt c (a.mark (j-m+1)) m‖*a.weight j by
      have := a.positive j; positivity)]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
