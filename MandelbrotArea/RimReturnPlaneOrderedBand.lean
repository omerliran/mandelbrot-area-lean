module

public import MandelbrotArea.RimReturnPlaneOrderedSimultaneous
public import MandelbrotArea.DiskSegment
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
# Both derivatives lie in compact annuli on the selected visits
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
/-- A large derivative of the inverse would map onto a disk strictly
larger than the target and containing it. This gives an attracting cycle. -/
public lemma inverse_ceiling (s : InfiniteReturns c) (p : 0 < R)
    (l : Lift c g y n (250*R)) (e : dist (g y) y ≤ 1024*R) :
    ‖deriv g y‖ < 24 := by
  by_contra! u
  apply no_short s n n le_rfl (disk_attracts (z:=y) l.radius (show 250*R < 400*R by linarith) ?_)
  intro z h
  have w : dist z (g y) < 250*R*‖deriv g y‖/4 := by
    linarith only [mul_le_mul_of_nonneg_left u p.le,e,p,mem_ball.mp h,dist_triangle_right z (g y) y]
  obtain ⟨v,m,rfl⟩ := koebe_quarter' l.ana l.inj (mem_ball.mpr w)
  rw [l.inv _ m]
  exact ball_subset_closedBall m

public lemma derivative_band (s : InfiniteReturns c) (p : 0 < R)
    (l : Lift c g y n (250*R)) (e : dist (g y) y ≤ 1024*R)
    (h : ‖deriv ((quad c)^[n]) (g y)‖ < 4) :
    1/24 < ‖deriv ((quad c)^[n]) (g y)‖ ∧
    1/4 < ‖deriv g y‖ ∧ ‖deriv g y‖ < 24 := by
  have b := inverse_ceiling s p l e
  have v := l.chain (mem_ball_self l.radius)
  have d := norm_nonneg (deriv ((quad c)^[n]) (g y))
  have k := norm_nonneg (deriv g y)
  have a : 0 < ‖deriv ((quad c)^[n]) (g y)‖ := d.lt_of_ne (by
    intro t;rw [← t,zero_mul] at v;norm_num at v)
  have j : 0 < ‖deriv g y‖ := k.lt_of_ne (by
    intro t;rw [← t,mul_zero] at v;norm_num at v)
  exact ⟨by linarith only [v,mul_lt_mul_of_pos_left b a],
    by linarith only [v,mul_lt_mul_of_pos_right h j],b⟩

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
