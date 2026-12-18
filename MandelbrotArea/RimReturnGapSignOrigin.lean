module

public import MandelbrotArea.RimReturnGapSignQuotient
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
# A uniform bound on the quotient at the original parameter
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

namespace SignCross
open Rescaling Rescaling.Span Coupled
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma difference (H : Core c R r D B) (p : a ∈ closedBall c r)
    (u : AnalyticOnNhd ℂ f (ball c R)) (v : AnalyticOnNhd ℂ g (ball c R))
    (x : ∀ t ∈ ball c R, f t ≠ 0) (y : ∀ t ∈ ball c R, g t ≠ 0)
    (w : ∀ t ∈ ball c R, f t ≠ g t) (e : f a = -g a) :
    ‖g c‖ ≤ Punctures.cost B 1 * dist (g c) (f c) := by
  have o := mem_closedBall_self (x:=c) (dist_nonneg.trans (mem_closedBall.mp p))
  rw [dist_eq_norm]
  have J (t) (m : t ∈ ball c R) : g t ≠ g t - f t := by
    intro F
    apply x t m
    linear_combination F
  apply (carry H p o le_rfl v (v.fun_sub u) y (fun _ b ↦ sub_ne_zero.mpr (w _ b).symm) J).upper
  rw [e,sub_neg_eq_add,← two_mul,norm_mul,Complex.norm_two]
  linarith only [norm_nonneg (g a)]

public theorem quotient_origin (h : Guided c n k L η) (m : Mark c (Y c) k L A)
    (d : Apart c R i Y) (v : clear c R k) (g : Pull c R k Y)
    (H : Core c R r D B) (p : a ∈ closedBall c r) (l : i < k)
    (e : critical i a = -(quad a)^[i] (Y a)) :
    ‖quotient Y (fun t ↦ (quad t)^[i] (Y t)) (k-i) c‖ ≤ 4*(Punctures.cost B 1*A)^2 := by
  have t := one_pos.trans_le (cost_one le_rfl B)
  have W := Coupled.shift g l.le
  have J := difference H p (fun z _ ↦ (critical_entire i).analyticAt z) W.ana
    (fun _ y ↦ v _ y _ l) (fun _ y ↦ g.simple_root l y) d e
  have T : ‖mulAt c ((quad c)^[i] (Y c)) (k-i)‖ * ‖(quad c)^[i] (Y c)‖ ≤
      Punctures.cost B 1*A*L := by
    linarith only [mul_le_mul_of_nonneg_left J
      (norm_nonneg (mulAt c ((quad c)^[i] (Y c)) (k-i))),
      mul_le_mul_of_nonneg_left (m.along i l.le) t.le]
  have o := mem_closedBall_self (x:=c) (dist_nonneg.trans (mem_closedBall.mp p))
  rw [quotient_norm,div_le_iff₀ (dist_pos.mpr (diagonal_free d (H.inside o)))]
  apply (pow_le_pow_left₀ (by positivity) T 2).trans
  rw [mul_pow (_ * _) L]
  linarith only [mul_le_mul_of_nonneg_left (h.safe h.short m.root)
    (sq_nonneg (Punctures.cost B 1*A))]

end SignCross

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
