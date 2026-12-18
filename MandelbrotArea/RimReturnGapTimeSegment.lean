module

public import MandelbrotArea.RimReturnGapTimeClear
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
# Losses at long intervals are paid from a fixed derivative budget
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

@[expose] public def Budget (c : ℂ) (n m : ℕ) (T K A : ℝ) : Prop :=
  ∀ {x y : ℂ} {i k : ℕ}, 0 < i → k+i ≤ n+1 → (quad c)^[k] y = 0 →
    (quad c)^[i] x = y → ‖x‖ ≤ T*‖critical n c‖ → ‖y‖ ≤ T*‖critical n c‖ →
    K ≤ A^(m*i/(n+1))*‖mulAt c x i‖

public theorem budget (b : 1 ≤ B) (p : 0 < m) (t : 1 ≤ T) (u : 1 ≤ K) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting →
      Shielded c n B → ¬Early c n m (16*(T+1)+8*K*T) → Budget c n m T K A := by
  obtain ⟨δ,d,H⟩ := full b p t
  let A := max 1 (4*K*T/δ)
  have a : 1 ≤ A := le_max_left _ _
  have V : 4*K*T ≤ A*δ := (div_le_iff₀ d).mp (le_max_right _ _)
  refine ⟨A,a,?_⟩
  intro c n s h e x y i k q l z E x₀ y₀
  have r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  rcases lt_or_ge (m*i) (n+1) with g|g
  · have J : ¬Early c n m (8*K*T) :=
      fun f ↦ e (f.mono le_rfl (le_add_of_nonneg_left (by positivity)))
    rw [Nat.div_eq_of_lt g,pow_zero,one_mul]
    exact expansion s t u J q g x₀ (by rwa [E])
  have J : ¬Early c n m (16*(T+1)) :=
    fun f ↦ e (f.mono le_rfl (le_add_of_nonneg_right (by positivity)))
  have L := (H s h J l z y₀ E).slope q
  have B₀ : A ≤ A^(m*i/(n+1)) := by
    simpa using pow_le_pow_right₀ a ((Nat.one_le_div_iff (Nat.succ_pos n)).mpr g)
  apply le_trans _ (mul_le_mul_of_nonneg_right B₀ (norm_nonneg (mulAt c x i)))
  apply le_of_mul_le_mul_right _ (show 0 < T*‖critical n c‖ by positivity)
  have W : δ*‖critical n c‖ ≤ 4*T*‖critical n c‖*‖mulAt c x i‖ := by
    linarith only [L,mul_le_mul_of_nonneg_right x₀ (norm_nonneg (mulAt c x i))]
  linarith only [mul_le_mul_of_nonneg_left W (zero_le_one.trans a),
    mul_le_mul_of_nonneg_right V r.le]

end TimeGap
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
