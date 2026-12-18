module

public import MandelbrotArea.RimReturnGapRingWindow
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
# Derivative supermultiplicativity across actual critical transitions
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

public theorem product (h : Jump c c k K i j) (g : q = Rescaling.gap i j) :
    K*‖dyn c (q+1)‖ * ‖dyn c (i+1)‖ ≤ 12*‖dyn c (j+1)‖ := by
  have e : j = q + (i+1) := by
    have L := h.lt
    unfold Rescaling.gap at g
    omega
  have d : Rescaling.Branch c k q K (sqsize c c i) := g.symm ▸ h.scale
  have t := d.variation (x:=critical (i+1) c) (by
    rw [critical_eq,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow,sqsize])
  have u := h.ret
  rw [← g,← critical_eq] at u
  have r := mul_le_mul_of_nonneg_right u (norm_nonneg (dyn c q))
  have a := mul_le_mul_of_nonneg_left t (norm_nonneg (critical j c))
  rw [Rescaling.critical_step c q,Rescaling.critical_step c j,
    show dyn c j = deriv ((quad c)^[q]) (critical (i+1) c)*dyn c (i+1) by
      rw [e,dyn_add],norm_mul]
  linarith only [mul_le_mul_of_nonneg_right r (norm_nonneg (dyn c (i+1))),
    mul_le_mul_of_nonneg_right a (norm_nonneg (dyn c (i+1)))]

public theorem skip (h : Jump c c k K i j) (t : 144 < K) (s : NoShort c k) :
    j ≤ 2*i+1 := by
  by_contra! a
  have o : i < Rescaling.gap i j := by unfold Rescaling.gap;omega
  have d := h.scale.earlier s o
  rw [critical_eq,← sqsize] at d
  linarith only [d,mul_lt_mul_of_pos_right t h.scale.positive,h.scale.positive]

public theorem past (h : Jump c c k K i j) (x : Exterior c k j K)
    (s : c ∉ attracting) (p : 6*scaleCost ≤ K) :
    k-j-1 ≤ Rescaling.gap i j := by
  have A := one_pos.trans_le scale_one
  have t : 6 < K := by linarith only [h.scale.large]
  by_contra! u
  have y := x.before s (by linarith only [t]) u
  have e := h.ret
  rw [← critical_eq] at e
  have U := mul_le_mul_of_nonneg_right p (norm_nonneg (critical (Rescaling.gap i j) c))
  linarith only [U,e,y,mul_le_mul_of_nonneg_right t.le (norm_nonneg (critical j c)),
    norm_nonneg (critical j c)]

end RootRing
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
