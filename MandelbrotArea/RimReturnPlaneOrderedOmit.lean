module

public import MandelbrotArea.RimReturnPlaneOrderedChain
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Two omitted preimages confine every fixed inner disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
/-- An analytic disk based at c and avoiding both p and q collapses on
any fixed smaller disk when p approaches the base much faster than q. -/
public theorem squeeze (d : 0 < δ) (s : 0 < r) (m : r < t)
    (b : 1 ≤ B) (v : 0 < C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c p q : ℂ} {D : ℝ} {f : ℂ → ℂ},
      0 < D → A*dist p c < D → D ≤ B*dist p q → dist p q ≤ C*D →
      AnalyticOnNhd ℂ f (ball 0 t) → f 0 = c →
      (∀ z ∈ ball (0:ℂ) t, f z ≠ p) → (∀ z ∈ ball (0:ℂ) t, f z ≠ q) →
      MapsTo f (closedBall 0 r) (ball c (δ*D)) := by
  let M := max 1 (2*C/δ)
  let L := 2*r/(t-r)
  have H : Punctures.Core 0 t r (t-r) L :=
    ⟨by linarith,by linarith,by unfold L;rw [mul_div_cancel₀ _ (by linarith)]⟩
  let A := max 1 (max (2/δ) (B*Punctures.cost L M))
  refine ⟨A,le_max_left ..,?_⟩
  intro c p q D f u a l w g y h k z e
  have n := one_pos.trans_le b
  have j : q-p ≠ 0 := sub_ne_zero.mpr (by
    intro v₀
    rw [v₀,dist_self,mul_zero] at l
    exact u.not_ge l)
  have Y : Punctures.Omits (fun x ↦ (f x-p)/(q-p)) 0 t := by
    refine ⟨fun x hx ↦ ((g _ hx).sub analyticAt_const).div analyticAt_const j,
      fun x hx ↦ div_ne_zero (sub_ne_zero.mpr (h x hx)) j,?_⟩
    intro x hx E
    exact k x hx (sub_left_inj.mp ((div_eq_one_iff_eq j).mp E))
  have i : 2*dist p c < δ*D := by
    have R := (mul_le_mul_of_nonneg_right (show 2/δ ≤ A from
      (le_max_left ..).trans (le_max_right ..)) (dist_nonneg (x:=p) (y:=c))).trans_lt a
    rwa [div_mul_eq_mul_div,div_lt_iff₀' d] at R
  rw [mem_ball]
  by_contra! X
  have X' : δ*D/2 < dist (f z) p := by linarith only [X,i,dist_triangle (f z) p c]
  have T : ‖((f z-p)/(q-p))⁻¹‖ ≤ M := by
    rw [norm_inv,norm_div,inv_div,← dist_eq_norm,← dist_eq_norm,dist_comm q p]
    apply le_trans _ (le_max_right ..)
    rw [div_le_div_iff₀ (lt_trans (by positivity) X') d]
    linarith only [mul_le_mul_of_nonneg_right w d.le,mul_lt_mul_of_pos_left X' v]
  have Q := H.apply e (mem_closedBall_self s.le) Y.inv (le_max_left ..) T
  have v₀ : 0 < dist c p := dist_pos.mpr (by rw [← y];exact h 0 (mem_ball_self (s.trans m)))
  rw [y,norm_inv,norm_div,inv_div,← dist_eq_norm,← dist_eq_norm,dist_comm q p,
    div_le_iff₀ v₀,dist_comm c p] at Q
  have e₀ : B*Punctures.cost L M ≤ A := (le_max_right ..).trans (le_max_right ..)
  exact a.not_ge (l.trans ((mul_le_mul_of_nonneg_left Q n.le).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right e₀ dist_nonneg)))

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
