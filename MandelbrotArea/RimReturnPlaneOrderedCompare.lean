module

public import MandelbrotArea.RimReturnPlaneOrderedOmit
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
# The same projection bounds the entire derivative loss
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
public lemma compare (a : Univalent.Punctured.Projection c U F)
    (h : Univalent.Punctured.Projection c S H) (p : 0 < r) (v : r < 1)
    (b : MapsTo F (closedBall 0 r) S) :
    ‖deriv F 0‖*r ≤ ‖deriv H 0‖ := by
  let f (z : ℂ) := (r:ℂ)*z
  have m : MapsTo f Renorm.disk (closedBall 0 r) := by
    intro z e
    rw [mem_closedBall,dist_zero_right]
    unfold f
    rw [norm_mul,Complex.norm_of_nonneg p.le]
    exact mul_le_of_le_one_right p.le (mem_ball_zero_iff.mp e).le
  have d : AnalyticOnNhd ℂ (F ∘ f) Renorm.disk :=
    fun _ e ↦ (a.ana _ (closedBall_subset_ball v (m e))).comp (analyticAt_const.mul analyticAt_id)
  have e : f 0 = 0 := mul_zero _
  have y := projection_upper h (by rw [comp_apply,e,a.at_zero]) d (b.comp m)
  have u : HasDerivAt f (r:ℂ) 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℂ)).const_mul (r:ℂ)
  rw [deriv_comp _ (a.ana _ (by rw [e];exact origin)).differentiableAt
    u.differentiableAt,e,u.deriv,norm_mul,Complex.norm_of_nonneg p.le] at y
  exact y

/-- The initial projection restricted to a smaller disk supplies the
lower bound even after all additional punctures have been deleted. -/
public theorem Sequence.sum (h : Sequence c U J₀ G₂ V₂)
    (a : Univalent.Punctured.Projection c U F) (p : 0 < r) (v : r < 1)
    (k : ball c ρ ⊆ U) (t : 0 < ρ)
    (b : MapsTo F (closedBall 0 r) (remaining U J₀ G₂)) :
    r*(1+(∑ i ∈ J₀, Univalent.Punctured.loss (V₂ i))/32) ≤ 1 := by
  obtain ⟨H,w,m⟩ := h.delete a
  have T := compare a w p v b
  have X : 0 ≤ ∑ i ∈ J₀, Univalent.Punctured.loss (V₂ i) :=
    Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have e := (mul_le_mul_of_nonneg_right T (by positivity)).trans m
  rw [mul_assoc] at e
  exact (mul_le_mul_iff_right₀ (t.trans_le (a.lower t k))).mp
    (e.trans_eq (mul_one _).symm)

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
