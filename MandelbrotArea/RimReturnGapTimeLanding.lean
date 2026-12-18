module

public import MandelbrotArea.RimReturnGapTimeProduct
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
# Uniform derivative growth in the number of visits along any precritical segment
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

@[expose] public def Lower (c : ℂ) (n : ℕ) (T K D : ℝ) : Prop :=
  ∀ {x y : ℂ} {i k : ℕ} {I : Finset ℕ},
    k+i ≤ n+1 → (quad c)^[k] y = 0 → (quad c)^[i] x = y →
    ‖x‖ ≤ T*‖critical n c‖ → ‖y‖ ≤ T*‖critical n c‖ →
    (∀ j ∈ I, j < i ∧ ‖(quad c)^[j] x‖ ≤ T*‖critical n c‖) →
    K^I.card ≤ D*‖mulAt c x i‖

public theorem lower (b : 1 ≤ B) (p : 0 < m) (t : 1 ≤ T) (u : 1 ≤ K) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting →
      Shielded c n B → ¬Early c n m (16*(T+1)+8*K*T) → Lower c n T K D := by
  obtain ⟨A,a,H⟩ := budget b p t u
  refine ⟨A^m,one_le_pow₀ a,?_⟩
  intro c n s h f x y i k I l z e x₀ y₀ w
  have J : m*i/(n+1) ≤ m := by
    have X := Nat.div_le_div_right (c:=n+1) (Nat.mul_le_mul_left m (show i ≤ n+1 by omega))
    rwa [Nat.mul_div_cancel _ (Nat.succ_pos n)] at X
  exact (Budget.product (H s h f) a u l z e x₀ y₀ w).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a J) (norm_nonneg _))

variable {P : ℕ → Prop}

public theorem landing (s : c ∉ attracting) (b : 1 ≤ B) (t : 1 ≤ T) (u : 1 ≤ K)
    (h : ¬Often P c B Early) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ n in atTop, P n → Shielded c n B → Lower c n T K D := by
  have v : 1 ≤ 16*(T+1)+8*K*T := by
    linarith only [t,mul_nonneg (zero_le_one.trans u) (zero_le_one.trans t)]
  obtain ⟨m,q,e⟩ := absent h v
  obtain ⟨D,f,F⟩ := lower b q t u
  exact ⟨D,f,e.mono (fun _ p y z ↦ F s z (p y z))⟩

public theorem from_landings (s : c ∉ attracting) (b : 1 ≤ B) (t : 1 ≤ T) (u : 1 ≤ K)
    (h : ∀ D : ℝ, 1 ≤ D → ∃ᶠ n in atTop,
      P n ∧ Shielded c n B ∧ ¬Lower c n T K D) : Often P c B Early := by
  by_contra e
  obtain ⟨D,d,F⟩ := landing s b t u e
  obtain ⟨_,⟨a,x,j⟩,w⟩ := ((h D d).and_eventually F).exists
  exact j (w a x)

end TimeGap
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
