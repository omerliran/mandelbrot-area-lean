module

public import MandelbrotArea.RimReturnGapFlatDisk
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
# Opposite values cannot occur close to a large suffix record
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
namespace PhaseFlat
open Rescaling Rescaling.Span RootRing SignCross
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma opposite (p : 0 < R) (q : AnalyticOnNhd ℂ f (closedBall a R)) (o : f a ≠ 0)
    (d : ∀ x ∈ closedBall a R, 4*R*‖deriv f x‖ ≤ ‖f x‖)
    (m : x ∈ closedBall a R) : f x ≠ -f a := by
  obtain ⟨y,u,w⟩ := (isCompact_closedBall a R).exists_isMaxOn ⟨x,m⟩ q.continuousOn.norm
  let K := ‖f y‖/(4*R)
  have B (z) (h : z ∈ closedBall a R) : ‖deriv f z‖ ≤ K :=
    (le_div_iff₀' (by positivity : 0 < 4*R)).mpr ((d _ h).trans (w h))
  have J (z) (h : z ∈ closedBall a R) : ‖f z - f a‖ ≤ ‖f y‖/4 := by
    have r := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun _ v ↦ (q _ v).differentiableAt) B (convex_closedBall a R) (mem_closedBall_self p.le) h
    have Z : ‖z-a‖ ≤ R := by rw [← dist_eq_norm];exact mem_closedBall.mp h
    exact r.trans ((mul_le_mul_of_nonneg_left Z (by unfold K;positivity : 0 ≤ K)).trans_eq
      (by unfold K;field_simp))
  intro e
  have t := J _ m
  rw [e,show -f a - f a = -(2*f a) by ring,norm_neg,norm_mul,Complex.norm_two] at t
  linarith only [t,J _ u,norm_sub_norm_le (f y) (f a),norm_pos_iff.mpr o]

public theorem disjoint (p : 0 < δ) (r : 2*δ ≤ 1) (v : 0 < A) (q : 0 < d) (K : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c a x : ℂ} {k i : ℕ} {R : ℝ} {Y : ℂ → ℂ},
      Vacant c k R A d Y → i < k →
      ‖dyn c i‖^2*dist (Y c) c ≤ K → M*dist (Y c) c < ‖critical i c‖^2 →
      (1+2*δ)*dist a c < R → dist x a ≤ d*dist (Y a) a →
      (quad a)^[i] x ≠ -critical i a := by
  obtain ⟨M,b,H⟩ := disk p r v q (show 0 < 1/(4*d) by positivity) K
  refine ⟨M,b,?_⟩
  intro c a x k i R Y h l u z o m
  have L : a ∈ ball c R := mem_ball.mpr (by
    linarith only [o,mul_nonneg p.le (dist_nonneg (x:=a) (y:=c))])
  have P := mul_pos q (dist_pos.mpr (h.ne _ L))
  rw [critical_eq]
  apply opposite P ((iterate_entire a i).mono (subset_univ _))
    (h.omits l L (by rw [dist_self]; linarith only [P])) _ (mem_closedBall.mpr m)
  intro y w
  have J := H h l u z o (mem_closedBall.mp w)
  have N := norm_pos_iff.mpr (h.omits l L (x:=y) (by linarith only [mem_closedBall.mp w,P]))
  rw [speed_eq,div_lt_div_iff₀ N (by positivity)] at J
  rw [(state a y i).2.deriv]
  change 4*(d*dist (Y a) a)*‖mulAt a y i‖ ≤ _
  linarith only [J]

end PhaseFlat
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
