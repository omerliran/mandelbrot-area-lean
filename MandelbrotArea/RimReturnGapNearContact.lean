module

public import MandelbrotArea.RimReturnGapNearMost
public import MandelbrotArea.SurgeryYoungerSigns
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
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
# Converting a local dynamical covering into a nearby center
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

namespace NearlyNeutral
variable {N : ℕ}

open Surgery.Younger

/-- A center at period i+1 and one short preimage near the critical
orbit imply a center at period dividing i+j+2. The only excluded
centers are those through period j+1. -/
public theorem contact (U : Punctures.Core c R r D L)
    (m : a ∈ closedBall c r) (e : critical i a = 0) (b : clear c R (j+1))
    (h : (quad c)^[j] z = 0)
    (l : Surgery.Younger.size L ^ 2 * dist z (critical (i+1) c) < dist z c) :
    ∃ x ∈ ball c R, critical (i+(j+1)) x = 0 := by
  have y : c ∈ closedBall c r := mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp m))
  obtain ⟨g,k,o⟩ := Punctures.extend b (U.inside y) (Nat.le_succ _) h
  have w (x : ℂ) (t : x ∈ ball c R) : g x-x ≠ 0 :=
    sub_ne_zero.mpr (k.ne b (Nat.lt_succ_self _) x t)
  obtain ⟨f,p,_,v⟩ := (k.ana.fun_sub analyticOnNhd_id).exists_root w (by decide : (2:ℕ) ≠ 0)
  have nz (x : ℂ) (t : x ∈ ball c R) : f x ≠ 0 :=
    fun d ↦ w x t (by rw [v x t,d];norm_num)
  let F := fun x ↦ critical i x / f x
  have A : AnalyticOnNhd ℂ F (ball c R) :=
    fun x u ↦ ((critical_entire i).analyticAt x).div (p _ u) (nz _ u)
  have E (x : ℂ) (t : x ∈ ball c R) :
      critical (i+1) x-x = F x ^ 2 * (g x-x) := by
    rw [critical_eq,iterate_succ_apply',quad,← critical_eq,add_sub_cancel_right,v x t]
    unfold F
    rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ (nz _ t))]
  by_contra! H
  have B (x : ℂ) (t : x ∈ ball c R) : F x ^ 2 ≠ 1 := by
    intro S
    have d := E x t
    rw [S,one_mul] at d
    apply H x t
    rw [show i+(j+1)=i+1+j by omega,critical_eq,add_comm,iterate_add_apply,
      ← critical_eq,sub_left_inj.mp d]
    exact k.ends x t
  have J := (Surgery.Younger.signs U m y A (by unfold F;rw [e,zero_div]) B).2
  have V := E c (U.inside y)
  rw [o] at V
  have W : (F c ^ 2 - 1)*(z-c) = critical (i+1) c-z := by linear_combination -V
  have X := mul_le_mul_of_nonneg_right J (norm_nonneg (z-c))
  rw [one_mul,mul_assoc,← norm_mul,W,← dist_eq_norm,← dist_eq_norm,dist_comm _ z] at X
  exact l.not_ge X

public lemma exact_hit (p : clear c R n) (w : a ∈ ball c R)
    (h : critical i a = 0) (u : i ≤ 2*n) : FirstHit a i := by
  refine ⟨h,?_⟩
  intro j t e
  have l : n ≤ j := le_of_not_gt (fun k ↦ p _ w j k e)
  have E : critical (j+1) a = a := by change critical j a ^ 2 + a = a;rw [e];ring
  apply p _ w (i-(j+1)) (by omega)
  rw [critical_eq]
  nth_rw 2 [← E]
  rw [critical_split,show j+1+(i-(j+1))=i by omega,h]

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
