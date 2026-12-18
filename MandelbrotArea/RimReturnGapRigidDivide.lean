module

public import MandelbrotArea.RimReturnGapRigidWeak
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
# A scaled divided difference on a disk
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

@[expose] public def quotient (f : ℂ → ℂ) (u : ℂ) (R : ℝ) :=
  fun z ↦ (R:ℂ)*dslope f u z

public lemma quotient_eq (f : ℂ → ℂ) (p : 0 < R) (u z : ℂ) :
    dist z u * ‖quotient f u R z‖ = R * dist (f z) (f u) := by
  rw [quotient,dist_eq_norm,dist_eq_norm,← sub_smul_dslope f u z,
    norm_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le,mul_left_comm]

public lemma quotient_bound (h : AnalyticOnNhd ℂ f univ) (p : 0 < R)
    (w : ∀ z ∈ closedBall x R, ‖f z‖ ≤ A) (b : dist u x ≤ R/32) :
    ∀ z ∈ closedBall x R, ‖quotient f u R z‖ ≤ 4*A := by
  let g := quotient f u R
  have G : Differentiable ℂ g := fun z ↦
    (analyticAt_const.mul (h z (mem_univ _)).dslope).differentiableAt
  intro z d
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball G.diffContOnCl _
    (by rw [closure_ball x p.ne']; exact d : z ∈ closure (ball x R))
  intro y a
  have J := mem_sphere.mp (frontier_ball_subset_sphere a)
  have l : R/2 ≤ dist y u := by linarith only [J,b,dist_triangle y u x,p]
  have H : dist (f y) (f u) ≤ 2*A := by
    rw [dist_eq_norm]
    linarith only [norm_sub_le (f y) (f u),w y (mem_closedBall.mpr J.le),
      w u (mem_closedBall.mpr (by linarith only [b,p]))]
  apply le_of_mul_le_mul_left _ p
  unfold g
  linarith only [mul_le_mul_of_nonneg_left H p.le,quotient_eq f p u y,
    mul_le_mul_of_nonneg_right l (norm_nonneg (quotient f u R y))]

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
