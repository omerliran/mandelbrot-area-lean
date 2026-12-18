module

public import MandelbrotArea.RimReturnGapExtendObstacle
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
# Quantitative propagation of small values to a concentric double disk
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

namespace Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

public theorem double (e : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {x : ℂ} {R h : ℝ} {f : ℂ → ℂ},
      0 < R → 0 < h → AnalyticOnNhd ℂ f univ →
      (∀ z ∈ closedBall x (64*R), ‖f z‖ ≤ 4*h) →
      (∀ z ∈ closedBall x R, ‖f z‖ ≤ θ*h) →
      ∀ z ∈ closedBall x (2*R), ‖f z‖ ≤ ε*h := by
  obtain ⟨N,V⟩ := many_small e
  obtain ⟨d,p,G⟩ := ContactsAtScale.mesh one_pos N
  obtain ⟨F,H,D⟩ := G 0
  obtain ⟨θ,t,W⟩ := V (N+1) (d/64) (by positivity)
  refine ⟨θ,t,?_⟩
  intro x R h f a b A C E z l
  let X := fun i ↦ x+((F i*R:ℝ):ℂ)
  have u (i) : dist (X i) x ≤ R := by
    unfold X
    rw [dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right (H i).1 a.le,
      mul_le_mul_of_nonneg_right (H i).2 a.le,a,mul_pos p a]
  have v (i j) (r : i < j) : d/64*(64*R) ≤ dist (X i) (X j) := by
    unfold X
    rw [dist_eq_norm,add_sub_add_left_eq_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right (D i j r) a.le])
      (neg_le_abs _)
  refine W (X:=X) (S:=Finset.univ) (x:=x) (by positivity) b (by simp) (by simp)
    A C (fun i _ ↦ by linarith only [u i,a]) ?_
    (fun i _ ↦ E _ (mem_closedBall.mpr (u i))) (by linarith only [mem_closedBall.mp l])
  intro i _ j _ o
  rcases lt_or_gt_of_ne o with r|r
  · exact v i j r
  rw [dist_comm]
  exact v j i r

end Extension

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
