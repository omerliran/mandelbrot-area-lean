module

public import MandelbrotArea.RimReturnPlaneOrderedEverywhere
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
# Covering a compact subdisk during successive cuts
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
open Continuation Duo
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

/-- A based self-map whose derivative is sufficiently close to one
covers the prescribed subdisk from a compact part of the source. -/
public theorem compact_cover (b : 0 < r) (l : r < 1) :
    ∃ τ ε : ℝ, 0 < τ ∧ τ < 1 ∧ 0 < ε ∧ ε ≤ 1/4 ∧
      ∀ {f : ℂ → ℂ}, Pointed f → 1 ≤ ‖deriv f 0‖+2*ε →
        ball (0:ℂ) r ⊆ f '' ball 0 τ := by
  let ε := (1-r)^2/64
  have p : 0 < ε := by unfold ε; exact div_pos (sq_pos_of_pos (by linarith)) (by norm_num)
  have a : ε ≤ 1/4 := by unfold ε; nlinarith only [b,l,mul_pos b (sub_pos.mpr l)]
  let τ := 1-ε
  have t : 0 < τ := by unfold τ; linarith only [a]
  have v : τ < 1 := by unfold τ; linarith only [p]
  refine ⟨τ,ε,t,v,p,a,?_⟩
  intro f h d x m
  obtain ⟨u,E₀⟩ := Ramified.root 0 x
  rw [quad,add_zero] at E₀
  subst x
  obtain ⟨A,B⟩ := Univalent.Punctured.progress b l (mem_ball_zero_iff.mp m)
  by_contra q
  let T : ℂ → ℂ := fun z ↦ (τ:ℂ)*z
  have k : MapsTo T Renorm.disk (ball 0 τ) := by
    intro z n
    rw [mem_ball_zero_iff,show T z = (τ:ℂ)*z from rfl,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg t.le]
    exact mul_lt_of_lt_one_right t (mem_ball_zero_iff.mp n)
  have e := (ball_subset_ball (x:=(0:ℂ)) v.le)
  have W : AnalyticOnNhd ℂ T Renorm.disk := fun _ _ ↦ analyticAt_const.mul analyticAt_id
  have N : Pointed (f ∘ T) :=
    ⟨fun z n ↦ (h.ana _ (e (k n))).comp (W _ n),fun z n ↦ h.into (e (k n)),by simp [T,h.zero]⟩
  obtain ⟨g,G,Q⟩ := square_lift A N (fun z m E ↦ q ⟨T z,k m,E⟩)
  have M := (square_map A).ana _ (G.into Charts.center_mem)
  have j : Univalent.Punctured.square u ∘ g =ᶠ[𝓝 0] f ∘ T :=
    by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos : (0:ℂ) ∈ Renorm.disk)] with z m
      exact Q z m
  have V := congrArg norm j.deriv_eq
  have E : T 0 = 0 := by simp [T]
  rw [deriv_comp _ M.differentiableAt (G.ana _ Charts.center_mem).differentiableAt,
    deriv_comp _ (h.ana _ (e (k Charts.center_mem))).differentiableAt
      (W _ Charts.center_mem).differentiableAt,
    G.zero,E,norm_mul,norm_mul,square_deriv A,show deriv T 0 = (τ:ℂ) by
      simpa only [T,mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul (τ:ℂ)).deriv,
    Complex.norm_real,Real.norm_of_nonneg t.le] at V
  have D := mul_le_of_le_one_right
    (show 0 ≤ 2*‖u‖/(1+‖u‖^2) by positivity) G.slope
  have L := mul_le_mul_of_nonneg_right h.slope p.le
  change ‖deriv f 0‖ * ε ≤ _ at L
  unfold τ at V
  linarith only [V,L,d,D,B,show 64*ε = (1-r)^2 by unfold ε; ring,p]

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
