module

public import MandelbrotArea.ChartSpacing
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
Use an inverse of the dynamical iterate on a disk about zero.
Differentiating the identity gives the spacing estimate directly
in terms of the derivative at the preimage.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

open Renorm
variable {a c z x : ℂ} {n i m : ℕ} {U V : Set ℂ} {φ ψ g : ℂ → ℂ} {r d δ : ℝ}

public structure CentralInverse (c : ℂ) (n : ℕ) (r : ℝ) (g : ℂ → ℂ) : Prop where
  pos : 0 < r
  ana : AnalyticOnNhd ℂ g (ball 0 r)
  inv : ∀ z ∈ ball 0 r, (quad c)^[n] (g z) = z

namespace CentralInverse
variable (h : CentralInverse c n r g)
include h

public lemma inj : InjOn g (ball 0 r) := by
  intro y hy z hz e
  rw [← h.inv y hy,e,h.inv _ hz]

public lemma derivative (hz : z ∈ ball 0 r) :
    (orbit c (g z) n).2 * deriv g z = 1 := by
  have d := (state c (g z) n).2.comp z (h.ana z hz).differentiableAt.hasDerivAt
  exact d.unique ((hasDerivAt_id' z).congr_of_eventuallyEq (by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using h.inv w hw))

public lemma disjoint (hz : z ∈ ball 0 r) (l : i < n) : (quad c)^[i] (g z) ≠ 0 :=
  fun e ↦ (left_ne_zero_of_mul_eq_one (h.derivative hz)) (precritical_zero l e)

public lemma spacing (k : 4*d*‖(orbit c (g 0) n).2‖ ≤ r) :
    Spacing c n (g 0) d := by
  have y := mem_ball_self (x := (0:ℂ)) h.pos
  have l := congrArg norm (h.derivative y)
  rw [norm_mul,norm_one] at l
  have b : d ≤ r*‖deriv g 0‖ / 4 := by
    have j := mul_le_mul_of_nonneg_right k (norm_nonneg (deriv g 0))
    rw [mul_assoc (4*d),l,mul_one] at j
    linarith
  intro i hi z e v
  by_contra! p
  obtain ⟨w,hw,rfl⟩ := koebe_quarter' h.ana h.inj
    (show z ∈ ball (g 0) _ by rw [mem_ball,dist_eq_norm]; exact p.trans_le b)
  rcases hi.eq_or_lt with l|l
  · subst i
    exact v (congrArg g ((h.inv _ hw).symm.trans e))
  · exact h.disjoint hw l e

end CentralInverse

end
end MandelbrotArea.Rigidity
