module

public import MandelbrotArea.RimReturnPlaneOrderedResidual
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
# Moving an inverse mark with bounded loss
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
public lemma displaced_loss (p : ‖w‖ < 1/64) (q : ‖v‖ < 1) :
    Univalent.Punctured.loss v ≤ 256*Univalent.Punctured.loss (mobius w v) := by
  have a : ‖w‖ < 1 := by linarith
  have b := norm_mobius_lt_one a q
  have y : ‖1-(starRingEnd ℂ) w*v‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_mul,RCLike.norm_conj]
    nlinarith only [a,q,norm_nonneg w]
  have h : 1/2 ≤ Flow.room w := by
    unfold Flow.room
    nlinarith only [p,norm_nonneg w]
  have k : 1-‖v‖ ≤ Flow.room v := by
    unfold Flow.room
    nlinarith only [q,norm_nonneg v]
  have d := Flow.defect a q
  have j : Flow.gap w v ≤ 2 * (1-‖mobius w v‖) := by
    unfold Flow.gap Flow.room
    nlinarith only [sq_nonneg (1-‖mobius w v‖)]
  have t : 1-‖v‖ ≤ 16*(1-‖mobius w v‖) := by
    have u := mul_le_mul h k (by linarith only [q]) (by linarith only [h])
    have l := mul_le_mul j (pow_le_pow_left₀ (norm_nonneg _) y 2) (sq_nonneg _)
      (by linarith only [b])
    linarith only [d,u,l]
  unfold Univalent.Punctured.loss
  linarith only [pow_le_pow_left₀ (show 0 ≤ 1-‖v‖ by linarith) t 2]

public lemma displaced_size (h : Univalent.Sheet g)
    (b : v ∈ Renorm.disk) (l : 1/2 ≤ ‖v‖) (m : ‖w‖ < 1/64) :
    dist (g 0) (g v) ≤ 2*dist (g w) (g v) := by
  have t : ball (0:ℂ) (1/2) ⊆ Renorm.disk := ball_subset_ball (by norm_num)
  have a : (1/2)*‖deriv g 0‖/4 ≤ dist (g v) (g 0) := by
    by_contra! e
    obtain ⟨x,k,d⟩ := koebe_quarter' (h.ana.mono t) (h.inj.mono t) (mem_ball.mpr e)
    have f := h.inj (t k) b d
    rw [f] at k
    exact l.not_gt (mem_ball_zero_iff.mp k)
  have i := (physical_growth h.ana h.inj (z:=w)
    (by rw [dist_zero_right];linarith only [m])).1
  rw [dist_zero_right] at i
  linarith only [i,a,mul_le_mul_of_nonneg_right m.le (norm_nonneg (deriv g 0)),
    dist_comm (g v) (g 0),dist_triangle_left (g 0) (g v) (g w),dist_comm (g 0) (g w),
    dist_comm (g v) (g w),dist_nonneg (x:=g v) (y:=g 0)]

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
