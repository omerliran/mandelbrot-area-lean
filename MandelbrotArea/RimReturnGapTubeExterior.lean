module

public import MandelbrotArea.RimReturnGapFlatQuiet
public import MandelbrotArea.RescaleAligned
public import MandelbrotArea.RescaleContactPath
public import MandelbrotArea.RescaleOrbitFree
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
# An omitted precritical annulus forces a suffix record without a marked point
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
namespace PhaseTube
open Rescaling Rescaling.Span Rescaling.Growth RootRing Preimages
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma exterior_suffix (h : Exterior c k i B) (s : c ∉ attracting)
    (u : 64*scaleCost ≤ B) : Suffix c k i 1 := by
  intro j l v
  have p := one_pos.trans_le Span.scale_one
  have q : 64 ≤ B := by linarith only [u,Span.scale_one]
  have N := norm_pos_iff.mpr (LocalSize.no_zero s i)
  have H : 0 < 2*‖critical i c‖ := by positivity
  have t := sq_pos_of_pos N
  have G (a) (o : a ≤ j-(i+1)) : 32*(2*‖critical i c‖) ≤ ‖critical a c‖ := by
    have w := h.before s (by linarith only [q]) (show a < k-i-1 by omega)
    apply le_of_mul_le_mul_left _ p
    linarith only [w,mul_le_mul_of_nonneg_right u N.le]
  have E : critical (i+1) c ∈ ball c ((B^2*sqsize c c i)/2) := by
    have X : dist (critical (i+1) c) c = sqsize c c i := by
      rw [critical_eq,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow,sqsize]
    rw [mem_ball,X,sqsize,← critical_eq]
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) q 2) t.le,t]
  have J := terminal_floor H G (fun z m e ↦ (mem_ball.mp m).not_ge
    (h _ (by omega) _ e).le) E
  rw [critical_eq (i+1),← iterate_add_apply,Nat.sub_add_cancel l,← critical_eq] at J
  linarith only [J,N]

end PhaseTube
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
