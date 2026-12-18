module

public import MandelbrotArea.RimReturnGapTimeSegment
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# Product estimate for arbitrary marked visits along a precritical orbit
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
namespace TimeGap
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma concat (m n : ℕ) (c x : ℂ) (i j : ℕ) (a : 1 ≤ A) :
    (A^(m*i/(n+1))*‖mulAt c ((quad c)^[j] x) i‖) * (A^(m*j/(n+1))*‖mulAt c x j‖)
      ≤ A^(m*(i+j)/(n+1))*‖mulAt c x (i+j)‖ := by
  have X : point c x j = (quad c)^[j] x := rfl
  rw [mul_mul_mul_comm,← pow_add,NeutralCycle.weight_add,X,norm_mul,Nat.mul_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a (Nat.div_add_div_le_add_div))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

public theorem Budget.product (Z : Budget c n m T K A) (a : 1 ≤ A) (u : 1 ≤ K)
    (l : k+i ≤ n+1) (z : (quad c)^[k] y = 0) (E : (quad c)^[i] x = y)
    (x₀ : ‖x‖ ≤ T*‖critical n c‖) (y₀ : ‖y‖ ≤ T*‖critical n c‖)
    (h : ∀ j ∈ I, j < i ∧ ‖(quad c)^[j] x‖ ≤ T*‖critical n c‖) :
    K^I.card ≤ A^(m*i/(n+1))*‖mulAt c x i‖ := by
  induction I using Finset.strongInductionOn generalizing k i y with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|U
    · rw [Finset.card_empty,pow_zero]
      rcases Nat.eq_zero_or_pos i with rfl|p
      · simp [mulAt,orbit]
      exact u.trans (Z p l z E x₀ y₀)
    let j := I.max' U
    have P : j ∈ I := I.max'_mem U
    obtain ⟨d,w⟩ := h _ P
    have D : (quad c)^[i-j] ((quad c)^[j] x) = y := by
      rwa [← iterate_add_apply,Nat.sub_add_cancel d.le]
    have Y : (quad c)^[k+(i-j)] ((quad c)^[j] x) = 0 := by
      rwa [iterate_add_apply,D]
    have H (t) (r : t ∈ I.erase j) :
        t < j ∧ ‖(quad c)^[t] x‖ ≤ T*‖critical n c‖ := by
      obtain ⟨o,g⟩ := Finset.mem_erase.mp r
      exact ⟨lt_of_le_of_ne (I.le_max' _ g) o,(h _ g).2⟩
    have W := ih (I.erase j) (Finset.erase_ssubset P) (i:=j) (by omega) Y rfl w H
    have J := Z (Nat.sub_pos_of_lt d) (by omega) z D w y₀
    have G : I.card = 1+(I.erase j).card := by
      rw [Finset.card_erase_of_mem P]
      have := Finset.card_pos.mpr U
      omega
    rw [G,pow_add,pow_one]
    have C := concat m n c x (i-j) j a
    rw [Nat.sub_add_cancel d.le] at C
    exact (mul_le_mul J W (by positivity) ((zero_le_one.trans u).trans J)).trans C

end TimeGap
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
