module

public import MandelbrotArea.RimReturnGapDebitEarlier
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
# An earlier crowd of two branches forces a late visit within one earlier period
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
namespace ProjectionRate
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem fast (b : 1 ≤ B) (a : 1 ≤ C) (u : 1 ≤ L) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {n j : ℕ}, c ∉ attracting → Shielded c n B → j < n →
      ‖critical j c‖ ≤ C*‖critical n c‖ → Crowd.Many c j 2 L →
      ∃ i < n, n-i ≤ j+1 ∧ ‖critical i c‖ ≤ T*‖critical n c‖ := by
  have E := one_pos.trans_le b
  have K := one_pos.trans_le scale_one
  have M := one_pos.trans_le u
  obtain ⟨T,t,H⟩ := collapse b (one_le_mul_of_one_le_of_one_le u (one_le_pow₀ a :
    1 ≤ C^2)) (by positivity : 0 < 1 / (B*scaleCost*L))
  refine ⟨T,t,?_⟩
  rintro c n j s h l z ⟨r,R,p,g,F,Y⟩
  by_contra! w
  have G (i : Fin 2) : dist (F i) c ≤ L*C^2*‖critical n c‖^2 := by
    apply ((mem_closedBall.mp (Y.inside i (mem_closedBall_self Y.inner.le))).trans g).trans
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) z _) M.le
  have J := H s h (by omega : j+1 ≤ n) w (Nat.lt_succ_self j) (Nat.lt_succ_self j)
    (Y.roots 0) (Y.roots 1) (G _) (G _)
  have X := (older s b h l.le).trans
    (mul_le_mul_of_nonneg_left p (mul_pos E K).le)
  have Z : 1 / (B*scaleCost*L) * ‖critical n c‖^2 ≤ r := by
    rw [one_div,inv_mul_le_iff₀ (by positivity),mul_assoc (B*scaleCost)]
    exact X
  linarith only [Y.gap 0 1 (by decide),Y.inner,J,Z]

public theorem slow (b : 1 ≤ B) (a : 1 ≤ C) (v : 1 ≤ A) :
    ∃ T K : ℝ, 1 ≤ T ∧ 1 ≤ K ∧ ∀ {c : ℂ} {n j : ℕ}, c ∉ attracting → Shielded c n B →
      j < n → ‖critical j c‖ ≤ C*‖critical n c‖ →
      (∀ i < n, n-i ≤ j+1 → T*‖critical n c‖ < ‖critical i c‖) →
        Crowd.Bounded c n j A K := by
  obtain ⟨L,K,u,k,Y⟩ := Crowd.one_step 2
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ a : 1 ≤ C^2) b)
    (one_le_mul_of_one_le_of_one_le v (one_le_mul_of_one_le_of_one_le b scale_one))
  obtain ⟨T,t,H⟩ := fast b a u
  refine ⟨T,K*C,t,one_le_mul_of_one_le_of_one_le k a,?_⟩
  intro c n j s h l z w
  apply older_disk s b h l.le z v k
  apply Y s (older_shield h l.le z)
  intro f
  obtain ⟨i,p,g,d⟩ := H s h l z f
  exact (w i p g).not_ge d

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
