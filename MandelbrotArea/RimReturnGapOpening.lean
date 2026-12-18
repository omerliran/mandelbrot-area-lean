module

public import MandelbrotArea.RimReturnGapRootArea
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
# A precritical root at uniformly bounded derivative and with all prefix comparisons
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

public lemma Guided.slow (h : Guided c n k L η) (t : 0 < T) (q : i ≤ n)
    (x₀ : ‖x‖ ≤ T*L) (r : (quad c)^[i] x = 0)
    (p : ‖mulAt c x i‖ ≤ D) :
    Slow c x i D (2*T) := by
  refine ⟨r,?_,p⟩
  intro j l
  have M : (quad c)^[i-j] ((quad c)^[j] x) = 0 := by
    rw [← iterate_add_apply,Nat.sub_add_cancel l.le,r]
  have J := h.root_value (Nat.sub_pos_of_lt l) (by omega) M
  linarith only [x₀,mul_le_mul_of_nonneg_left J t.le]

public lemma Matched.slope (m : Matched c y k L η) (h : Guided c n k L η) :
    L * ‖mulAt c y k‖ ≤ (8192*stretch (1-η)^2)/η^4 := by
  have a := h.small
  have E : ‖dyn c (k+1)‖ = 2*‖critical k c‖ * ‖dyn c k‖ := by
    change ‖mulAt c c (k+1)‖ = _
    rw [mulAt_step,norm_mul,norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,critical_eq]
    rfl
  rw [le_div_iff₀ (by positivity)]
  linarith only [h.upper,E,
    mul_le_mul_of_nonneg_right (h.earlier k le_rfl) (norm_nonneg (dyn c k)),
    mul_le_mul_of_nonneg_left (m.slopes k le_rfl).2 h.pos.le]

public lemma Matched.opening (m : Matched c (quad c x) k L η)
    (h : Guided c n k L η) (q : T = 1+(9*(1/η^3)+16)) :
    ‖x‖ ≤ T*L ∧
    Slow c x (k+1) (2*T*((8192*stretch (1-η)^2)/η^4)) (2*T) := by
  have a := h.small
  have v := h.pos
  have b : 0 < T := by rw [q];positivity
  have e : (quad c)^[k+1] x = 0 := by rw [iterate_succ_apply]; exact m.zero
  have Z : ‖x‖ ≤ T*L := by
    have X := m.close
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow] at X
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,q]
    have K : 0 < 9 * (1/η^3) + 16 := by positivity
    exact X.trans (mul_le_mul_of_nonneg_right
      (by linarith only [K,sq_nonneg (9 * (1/η^3) + 16)]) (sq_nonneg _))
  refine ⟨Z,h.slow b h.short Z e ?_⟩
  have E : ‖mulAt c x (k+1)‖ = ‖mulAt c (quad c x) k‖ * (2*‖x‖) := by
    rw [NeutralCycle.weight_add,norm_mul]
    have j : ‖mulAt c x 1‖ = 2*‖x‖ := by simp [mulAt,orbit]
    rw [j];rfl
  rw [E]
  linarith only [mul_le_mul_of_nonneg_right Z (norm_nonneg (mulAt c (quad c x) k)),
    mul_le_mul_of_nonneg_left (m.slope h) b.le]

public theorem Guided.opening (h : Guided c n k L η) (s : NoShort c (k+1)) :
    ∃ x, Matched c (quad c x) k L η ∧
      ‖x‖ ≤ (1+(9*(1/η^3)+16))*L ∧
      Slow c x (k+1) (2*(1+(9*(1/η^3)+16))*((8192*stretch (1-η)^2)/η^4))
        (2*(1+(9*(1/η^3)+16))) := by
  obtain ⟨y,M⟩ := h.matching s
  obtain ⟨x,rfl⟩ := MandelbrotArea.Periods.Ramified.root c y
  exact ⟨x,M,M.opening h rfl⟩

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
