module

public import MandelbrotArea.RimReturnGapNearTest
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
# Multiples of a period on a bounded disk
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

public lemma powers (h : (quad c)^[q] z = z) (n : ℕ) :
    (quad c)^[n*q] z = z ∧ mulAt c z (n*q) = mulAt c z q ^ n := by
  induction n with
  | zero => rw [Nat.zero_mul,pow_zero];exact ⟨rfl,rfl⟩
  | succ n ih =>
    have e : point c z q = z := h
    rw [Nat.succ_mul,iterate_add_apply,h,NeutralCycle.weight_add,e,pow_succ,ih.2]
    exact ⟨ih.1,rfl⟩

/-- A local bound and expansion at a single point give a common
injectivity radius there. -/
public lemma radius (a : 0 < α) (b : 0 < B) (p : 0 < L)
    (h : AnalyticOnNhd ℂ f univ) (w : 1 ≤ ‖deriv f x‖)
    (d : ∀ z ∈ closedBall x (α*L^2), dist (f z) (f x) ≤ B*L^2) :
    InjOn f (ball x (α/(4*(4*B/α+1))*L^2)) := by
  rw [div_mul_eq_mul_div,show α*L^2/(4*(4*B/α+1)) =
    (α*L^2/2)/(2*(4*B/α+1)) by field_simp; ring]
  apply Growth.small_inj h (by positivity) (by positivity) (one_pos.trans_le w)
  intro z y
  have D (v) (l : v ∈ ball z (α*L^2/2)) :
      dist (f v) (f x) ≤ B*L^2 := d v (mem_closedBall.mpr
    (by linarith only [dist_triangle v z x,mem_ball.mp l,mem_ball.mp y]))
  have W : MapsTo f (ball z (α*L^2/2)) (closedBall (f z) (2*(B*L^2))) := by
    intro v l
    rw [mem_closedBall]
    linarith only [D v l,D z (mem_ball_self (by positivity)),dist_triangle_right (f v) (f z) (f x)]
  have A := Complex.norm_deriv_le_div_of_mapsTo_ball
    (h.differentiableOn.mono (subset_univ _)) W (by positivity)
  refine A.trans ?_
  rw [show 2*(B*L^2)/(α*L^2/2) = 4*B/α by field_simp;norm_num]
  exact le_mul_of_one_le_right (by positivity) w

public lemma half_base (h : Base c k L) : Base c k (L/2) := by
  have P := h.pos
  have U : ball c ((L/2)^2/4) ⊆ ball c (L^2/4) :=
    ball_subset_ball (by linarith only [sq_nonneg L])
  refine ⟨half_pos P,fun i j ↦ (half_le_self P.le).trans (h.earlier i j),by positivity,
    (h.clear.injective le_rfl).mono U,?_⟩
  intro i j x a e
  exact h.clear.avoids i j x (U a) e

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
