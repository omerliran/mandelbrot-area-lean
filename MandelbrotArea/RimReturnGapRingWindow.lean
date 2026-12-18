module

public import MandelbrotArea.RimReturnGapRingSides
public import MandelbrotArea.RescalePowerWindow
public import MandelbrotArea.RescaleClearance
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
# A bounded derivative in a central branch forces a short time interval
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
namespace RootRing
open Rescaling Rescaling.Span
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem short_or_large (p : 0 < m) (u : 1 ≤ A) (v : 0 < δ) :
    ∃ B : ℝ, 144 ≤ B ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ k in atTop, δ ≤ Contacts.gain c k →
        ∀ {q : ℕ} {K d : ℝ}, B ≤ K → Rescaling.Branch c k q K d →
          m*(q+1) ≤ k ∨ A < ‖dyn c (q+1)‖ := by
  obtain ⟨C,b,G⟩ := Powers.multiples p u v
  have a := one_pos.trans_le u
  refine ⟨max 144 (23*A*C),le_max_left _ _,?_⟩
  intro c h f
  have s := h.exceptional_mem.2
  obtain ⟨N,g⟩ := eventually_atTop.1 (G s f)
  filter_upwards [eventually_ge_atTop (m*(N+1))] with k t
  intro r q K d l z
  by_contra! x
  have D : Contacts.Deep c q C := by
    intro i w
    apply le_of_mul_le_mul_left _ (show 0 < 23*A by positivity)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans l) (norm_nonneg _)).trans
      (z.deep (no_short h _) w x.2)
  have L : N ≤ q := by
    by_contra! Q
    exact x.1.not_ge ((Nat.mul_le_mul_left m (Nat.succ_le_succ Q.le)).trans t)
  have R := g q L D x.2
  have J : (1+δ)*proximity c k ≤ proximity c (k-1) := by
    rw [Contacts.gain,le_sub_iff_add_le,le_div_iff₀ (proximity_pos s k),add_comm] at r
    exact r
  have W := proximity_mono c (Nat.sub_le_sub_right z.short.le 1)
  have X := proximity_mono c (show k ≤ m*(q+1)-1 by omega)
  exact R.not_ge ((mul_le_mul_of_nonneg_left X (by positivity : 0 ≤ 1+δ)).trans (J.trans W))

end RootRing
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
