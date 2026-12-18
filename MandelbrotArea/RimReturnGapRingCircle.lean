module

public import MandelbrotArea.RimReturnGapSignGain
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
# Control from a circle free of a second value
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

public theorem circle {N : ℕ} (v : Capacity 1 (Rigidity.safe (1/2)) N) (p : 0 < R)
    (b : AnalyticOnNhd ℂ f (closedBall c R)) (d : ∀ z ∈ closedBall c R, f z ≠ 0)
    (o : ∀ z ∈ sphere c R, Omits f z ((1/2)*R)) (u : x ∈ closedBall c R)
    (e : ‖f x‖ = 1) (m : y ∈ closedBall c R) : ‖f y‖ ≤ Contacts.lift 2 N := by
  have S : ∃ z ∈ sphere c R, ‖f z‖ ≤ 2 := by
    by_contra! h
    have T := Contacts.minimum (B:=1/2) p b d (fun _ w ↦ by linarith only [h _ w]) u
    rw [e] at T
    norm_num at T
  obtain ⟨z,l,q⟩ := S
  have r : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  rw [← closure_ball _ p.ne'] at m
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (b.mono closure_ball_subset_closedBall).differentiableOn.diffContOnCl ?_ m
  rw [frontier_ball _ p.ne']
  intro y h
  exact connected v (by norm_num) p (isPreconnected_sphere r c R)
    (a:=c) (fun _ u ↦ by rw [mem_sphere.mp u,one_mul]) o l h (by norm_num) q

public theorem both {N : ℕ} (v : Capacity 1 (Rigidity.safe (1/2)) N) (p : 0 < R)
    (b : AnalyticOnNhd ℂ f (closedBall c R)) (d : ∀ z ∈ closedBall c R, f z ≠ 0)
    (o : ∀ z ∈ sphere c R, Omits f z ((1/2)*R)) (u : x ∈ closedBall c R)
    (e : ‖f x‖ = 1) (m : y ∈ closedBall c R) :
    ‖f y‖ ≤ Contacts.lift 2 N ^ 2 * ‖f c‖ := by
  have b' : AnalyticOnNhd ℂ (fun z ↦ (f z)⁻¹) (closedBall c R) :=
    fun z m ↦ (b _ m).inv (d _ m)
  have a₀ := mem_closedBall_self (x:=c) p.le
  have U := circle v p b' (fun _ m ↦ inv_ne_zero (d _ m)) (fun _ m ↦ (o _ m).inv)
    u (by rw [norm_inv,e,inv_one]) a₀
  rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (d _ a₀))] at U
  rw [pow_two,mul_assoc]
  exact (circle v p b d o u e m).trans
    (le_mul_of_one_le_right (zero_le_one.trans (lift_one (by norm_num) _)) U)

end RootRing
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
