module

public import MandelbrotArea.RimReturnGapSignOmissions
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
# Parameter and dynamical derivative bounds from a missed sign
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

public theorem dynamic (h : Guided c n k L η) (m : Mark c (Y c) k L A)
    (b : 1 ≤ A) (d : Apart c R i Y) (v : clear c R k) (g : Pull c R k Y)
    (H : Core c R r D B) (p : a ∈ closedBall c r) (l : i < k)
    (e : critical i a = -(quad a)^[i] (Y a)) :
    ‖dyn a (i+1)‖ * dist (Y a) a ≤
      2*angle*Punctures.cost B (4*A)*‖(quad a)^[i] (Y a)‖^2 := by
  have X := one_pos.trans_le (cost_one (by linarith only [b] : 1 ≤ 4*A) B)
  have P := div_pos (dist_pos.mpr (diagonal_free d (H.inside p))) X
  have J := opposite (f:=(quad a)^[i]) (g:=fun _ ↦ (quad a)^[i] (Y a)) P
    ((iterate_entire a i).mono (subset_univ _)) analyticOnNhd_const
    (fun _ u ↦ (omissions h m b d v g H p l u).1)
    (fun _ _ ↦ g.simple_root l (H.inside p))
    (fun _ u ↦ (omissions h m b d v g H p l u).2) (by rw [← critical_eq,e])
  have V : deriv (-(fun _ : ℂ ↦ (quad a)^[i] (Y a))) a = 0 :=
    deriv_const a (-(quad a)^[i] (Y a))
  rw [V,sub_zero,show deriv ((quad a)^[i]) a = dyn a i from (state a a i).2.deriv,
    ← critical_eq,mul_div_assoc',div_le_iff₀ X] at J
  rw [critical_step,e,norm_neg]
  rw [e,norm_neg] at J
  linarith only [mul_le_mul_of_nonneg_left J (norm_nonneg ((quad a)^[i] (Y a)))]

public lemma negative (w : Pull c R (j+1) W) : Pull c R (j+1) (-W) := by
  refine ⟨w.ana.neg,?_⟩
  intro x y
  rw [iterate_succ_apply,Pi.neg_apply,quad,neg_sq]
  exact w.ends _ y

public theorem parameter (v : clear c R k) (w : Pull c R (j+1) W)
    (H : Core c R r D B) (p : a ∈ closedBall c r) (l : i+(j+1)=k)
    (d : ∀ x ∈ ball c R, critical i x ≠ W x) (e : critical i a = -W a) :
    FirstHit a k ∧ D * ‖centerDerivative a k‖ ≤
      angle * ‖dyn a (i+1)‖ * ‖mulAt a (W a) (j+1)‖^2 := by
  have U := H.sub p
  have J := opposite H.pos (fun x _ ↦ (critical_entire i).analyticAt x) (w.ana.mono U)
    (fun _ y ↦ v _ (U y) i (by omega)) (fun _ y ↦ w.nonzero v (by omega) _ (U y))
    (fun _ y ↦ d _ (U y)) e
  have G := negative w
  have Z : ‖mulAt a ((-W) a) (j+1)‖ = ‖mulAt a (W a) (j+1)‖ :=
    Coupled.same (by rw [Pi.neg_apply,quad,quad,neg_sq]) (Nat.succ_pos _)
  subst k
  rw [show i+(j+1) = i+j+1 by omega] at v
  have f := split_first v (show i ≤ i+j by omega) (show j ≤ i+j by omega)
    (H.inside p) G e.symm
  have Q : Pull a D (j+1) (-W) := ⟨G.ana.mono U,fun _ t ↦ G.ends _ (U t)⟩
  exact ⟨f,by rw [← Z]; exact center_price H.pos Q e.symm f J⟩

end SignCross

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
