module

public import MandelbrotArea.RimReturnPlaneFlightDeep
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
# The same interval in every limiting projection along a single sequence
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
open Sweep.LimitPosts
variable {S₀ : ℝ → ℕ → Prop} {Q : ℕ → Prop}

@[expose] public def resolution (n : ℕ) : ℝ := 1/(n+1:ℝ)

public lemma resolution_pos (n : ℕ) : 0 < resolution n := by unfold resolution; positivity

public lemma resolution_lim : Tendsto resolution atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- A single sequence gives the interval in every free ultralimit. -/
public theorem Screen.project (h : Screen c S₀) :
    ∃ κ : ℕ → ℕ, (∀ n, S₀ (resolution n) (κ n)) ∧
    ∃ x : ℂ, ∃ r d : ℝ, 0 ≤ r ∧ 0 < d ∧ d ≤ 1 ∧ ‖x‖+r ≤ 1/d ∧
    ∀ L : Ultrafilter ℕ, (L:Filter ℕ) ≤ atTop →
      Icc r (r+d) ⊆ (fun z ↦ dist z x) '' postLimit (L:Filter ℕ) c κ := by
  obtain ⟨x,r,d,g,p,t,m,F⟩ := h
  choose k Q Y using fun n : ℕ ↦ F n _ (resolution_pos n)
  refine ⟨k,Q,x,r,d,g,p,t,m,?_⟩
  intro L a v b
  choose j _ H using fun n ↦ Y n v b
  let Z := fun n ↦ critical (j n) c/critical (k n) c
  obtain ⟨z,U⟩ := Univalent.cluster (M:=1/d+2) L Z (by
    intro n
    have y : resolution n ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity : (0:ℝ) ≤ n+1)
    have e : |dist (Z n) x - v| < resolution n := H n
    rw [abs_lt] at e
    linarith only [e.2,y,b.2,m,t,norm_sub_norm_le (Z n) x,dist_eq_norm (Z n) x])
  refine ⟨z,?_,?_⟩
  · intro ε e
    exact (Metric.tendsto_nhds.mp U _ e).mono fun n w ↦ ⟨j n,w.le⟩
  have w : Tendsto (fun n ↦ dist (Z n) x) (L:Filter ℕ) (𝓝 v) := by
    apply Metric.tendsto_nhds.mpr
    intro ε e
    filter_upwards [(resolution_lim.mono_left a).eventually (gt_mem_nhds e)] with n l
    rw [Real.dist_eq]
    exact (H n).trans l
  exact tendsto_nhds_unique (U.dist tendsto_const_nhds) w

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
