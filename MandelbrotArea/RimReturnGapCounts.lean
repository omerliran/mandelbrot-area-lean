module

public import MandelbrotArea.RimReturnGapEarly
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
# Counting critical visits before a guided return by packing precritical roots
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

public lemma suffix_point (h : (quad c)^[k] y = 0) (p : j ≤ k) :
    (quad c)^[k-j] ((quad c)^[j] y) = 0 := by
  rw [← iterate_add_apply,Nat.sub_add_cancel p,h]

public lemma suffix_injective (s : InfiniteReturns c) (e : (quad c)^[k] y = 0)
    (p : i < k) (q : j < k) (l : i ≠ j) :
    (quad c)^[i] y ≠ (quad c)^[j] y := by
  have H (i j) (u : i < j) (w : j < k) (v : (quad c)^[i] y = (quad c)^[j] y) :
      False := by
    have J := suffix_point e (u.trans w).le
    rw [v,show k-i=(j-i)+(k-j) by omega,iterate_add_apply,suffix_point e w.le] at J
    have U := s.no_center (j-i-1)
    rw [critical_eq] at U
    rw [show j-i=j-i-1+1 by omega,iterate_succ_apply,show quad c 0 = c by simp [quad]] at J
    exact U J
  rcases l.lt_or_gt with v|v
  · exact H i j v q
  exact fun w ↦ H j i v p w.symm

public lemma Matched.suffix (m : Matched c y k L η) (h : Guided c n k L η)
    (p : j < k) (q : ‖critical j c‖ ≤ T*L)
    (t : 1 < 16*‖dyn c (j+1)‖) (v : 0 < T) :
    ‖mulAt c ((quad c)^[j] y) (k-j)‖ ≤
      (131072*T*((8192*stretch (1-η)^2)/η^4))/η^4 := by
  have a := h.small
  have E : ‖dyn c (j+1)‖ = 2*‖critical j c‖ * ‖dyn c j‖ := by
    change ‖mulAt c c (j+1)‖ = _
    rw [mulAt_step,norm_mul,norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,critical_eq]
    rfl
  have J : ‖mulAt c y k‖ =
      ‖mulAt c ((quad c)^[j] y) (k-j)‖ * ‖mulAt c y j‖ := by
    have U := NeutralCycle.weight_add c y (k-j) j
    rw [Nat.sub_add_cancel p.le] at U
    rw [U,norm_mul]
    rfl
  have F : η^4 ≤ 131072*T*L*‖mulAt c y j‖ := by
    have D : 1 ≤ 32*T*L*‖dyn c j‖ := by
      linarith only [E,t,mul_le_mul_of_nonneg_right q (norm_nonneg (dyn c j))]
    have W := h.pos
    linarith only [mul_le_mul_of_nonneg_left D (by positivity : 0 ≤ η^4),
      mul_le_mul_of_nonneg_left (m.slopes j p.le).1 (mul_pos v W).le]
  rw [le_div_iff₀ (by positivity)]
  have S := m.slope h
  rw [J] at S
  linarith only [mul_le_mul_of_nonneg_left S v.le,mul_le_mul_of_nonneg_right F
    (norm_nonneg (mulAt c ((quad c)^[j] y) (k-j)))]

end Gap

namespace Gap
variable {I : Finset ℕ}

/-- A bound for the number of visits to the prescribed disk which
have derivative larger than 1/16 after the critical step. -/
public theorem Guided.count (h : Guided c n k L η) (s : InfiniteReturns c) (v : 0 < T)
    (w : ∀ j ∈ I, j < k)
    (q : ∀ j ∈ I, ‖critical j c‖ ≤ T*L)
    (t : ∀ j ∈ I, 1 < 16*‖dyn c (j+1)‖) :
    (I.card : ℝ) ≤ (32*(9*stretch (1-η)*T)*
      ((131072*T*((8192*stretch (1-η)^2)/η^4))/η^4))^2 := by
  obtain ⟨y,m⟩ := h.matching (no_short s _)
  have A := h.small
  have B := one_pos.trans_le (stretch_one h.small h.one)
  apply h.root_count (X:=fun j ↦ (quad c)^[j] y) (d₀:=fun j ↦ k-j)
    (by positivity) (by positivity)
  · intro i e
    rw [mul_assoc (9*stretch _)]
    exact (m.values i (w i e)).2.trans
      (mul_le_mul_of_nonneg_left (q i e) (by positivity))
  · intro j e
    exact ⟨Nat.sub_pos_of_lt (w _ e),by omega,suffix_point m.zero (w _ e).le⟩
  · exact fun i e j f ↦ suffix_injective s m.zero (w _ e) (w _ f)
  exact fun j e ↦ m.suffix h (w _ e) (q _ e) (t _ e) v

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
