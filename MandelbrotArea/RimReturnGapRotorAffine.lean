module

public import MandelbrotArea.RimReturnGapRotorMark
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
# An affine isometry with a separated orbit must be a translation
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

namespace Rotor
variable {θ ν μ : ℝ}

public theorem separated_isometry (u : ∀ x y, dist (f x) (f y) = dist x y)
    (w : ∀ j : ℕ, 0 < j → 1 ≤ B * dist (f^[j] z) z) : ∀ x, f x ≠ x := by
  intro x e
  have q (j : ℕ) (a b : ℂ) : dist (f^[j] a) (f^[j] b) = dist a b := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply',iterate_succ_apply',u,ih]
  have k (j : ℕ) : f^[j] z ∈ closedBall x (dist z x) := by
    rw [mem_closedBall]
    have H := q j z x
    rw [iterate_fixed e] at H
    exact H.le
  obtain ⟨a,_,φ,E,H⟩ := (isCompact_closedBall x (dist z x)).tendsto_subseq
    (x:=fun i ↦ f^[i] z) k
  have T : Tendsto (fun n ↦ B*dist (f^[φ (n+1)] z) (f^[φ n] z)) atTop (𝓝 0) := by
    have V := ((H.comp (tendsto_add_atTop_nat 1)).dist H).const_mul B
    rwa [dist_self,mul_zero] at V
  have D : 1 ≤ (0:ℝ) := by
    apply ge_of_tendsto' T
    intro n
    have l := E (Nat.lt_succ_self n)
    have W := q (φ n) (f^[φ (n+1)-φ n] z) z
    rw [← iterate_add_apply,Nat.add_sub_of_le l.le] at W
    rw [W]
    exact w _ (Nat.sub_pos_of_lt l)
  exact one_pos.not_ge D

public theorem translation (v : ‖a‖ = 1)
    (w : ∀ j : ℕ, 0 < j → 1 ≤ B * dist ((fun z ↦ x+a*z)^[j] z) z) : a = 1 := by
  by_contra h
  have u (y z : ℂ) : dist (x+a*y) (x+a*z) = dist y z := by
    rw [dist_eq_norm,add_sub_add_left_eq_sub,← mul_sub,norm_mul,v,one_mul,dist_eq_norm]
  apply separated_isometry (f:=fun z ↦ x+a*z) u w (x/(1-a))
  have t := sub_ne_zero.mpr (Ne.symm h)
  field_simp
  ring

/-- A rescaled holomorphic map with a marked orbit. Before it leaves
the large disk, the marked orbit stays a fixed distance away from
its initial point. -/
public structure Motion (F : ℂ → ℂ) (z a : ℂ) (A B K α ε : ℝ) : Prop where
  initial : ‖z‖ ≤ K
  shift : ‖F 0‖ ≤ A
  upper : ‖a‖ ≤ 1+ε
  lower : 1 ≤ (1+ε)*‖a‖
  error : ∀ w, 16*ε*‖w‖ < α → α*‖F w-(F 0+a*w)‖ ≤ 256*ε*‖w‖^2
  separated : ∀ j : ℕ, 0 < j → (∀ l < j, 16*ε*‖F^[l] z‖ < α) →
    1 ≤ B*dist (F^[j] z) z

end Rotor

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
