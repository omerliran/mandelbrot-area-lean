module

public import MandelbrotArea.RimReturnPlaneReachDerivative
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
# Neutrality of all isolated collisions when the obstruction persists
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
namespace Reach

open Duo
variable {σ₀ : ι → ℕ}

/-- Every collision at an isolated position must have asymptotically
neutral multiplier if the wall obstruction persists. -/
public theorem necessary_neutral (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (g : Accumulation (postLimit (L:Filter ι) c κ₀) (clear (L:Filter ι) c κ₀))
    (a : ∀ S ⊆ clear (L:Filter ι) c κ₀, IsCompact S → ∃ W, Wall (L:Filter ι) c κ₀ S W)
    (i : Isolated (clear (L:Filter ι) c κ₀) x)
    (u : Tendsto (fun v ↦ Moment.point c (κ₀ v) (ν₀ v)) (L:Filter ι) (𝓝 x))
    (v : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in (L:Filter ι), Shielded c (κ₀ l) B ∧
      Revisit c (κ₀ l) (ν₀ l) (σ₀ l) T η ε) :
    ∃ G : ℂ → ℂ, ∃ R : ℝ,
      LocalReturn (postLimit (L:Filter ι) c κ₀) x G R ∧
      ‖deriv G 0‖ = 1 ∧
      Tendsto (fun l ↦ dyn c (σ₀ l) / dyn c (ν₀ l)) (L:Filter ι) (𝓝 (deriv G 0)) := by
  obtain ⟨G,R,p,d,f,z,w,y,A,D⟩ := Revisit.analytic_limit L s b t e v
  have H : LocalReturn (postLimit (L:Filter ι) c κ₀) x G R := by
    refine ⟨p,d,f,z,w,y,?_⟩
    intro q h m
    rw [dist_eq_norm] at m
    exact Revisit.forward s u (regular A d isOpen_ball (mem_ball_zero_iff.mpr m)) h
  refine ⟨G,R,H,le_antisymm ?_ w,D.congr' ?_⟩
  · by_contra! r
    have F : Focused (L:Filter ι) c κ₀ B T η (fun _ _ ↦ True) x := by
      intro ε l
      filter_upwards [v ε l,Metric.tendsto_nhds.mp u ε l] with q j m
      exact ⟨j.1,_,_,j.2,trivial,m.le⟩
    have P := repelling s i ((v 1 one_pos).mono fun _ m ↦ m.2.last) u H A r
    obtain ⟨S,j,k,n⟩ := no_wall g (fun _ j ↦ all_isolated L s b t e F i P j)
    exact n (a S j k)
  filter_upwards [v 1 one_pos] with q j
  exact lag_deriv s j.2.first.le

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
