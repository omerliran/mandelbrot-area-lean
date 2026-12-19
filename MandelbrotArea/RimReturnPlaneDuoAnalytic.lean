module

public import MandelbrotArea.RimReturnPlaneDuoBounds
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
# Classification of the limiting map at one strong revisit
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
namespace Duo
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

namespace Revisit

variable {σ₀ : ι → ℕ}

/-- A close revisit with strong first visit has a noncontracting unstable
limit fixing zero. No assumption on the parameter derivative is used. -/
public theorem analytic_limit (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (ν₀ v) (σ₀ v) T η ε) :
    let Y := fun v ↦ lagMap c (κ₀ v) (ν₀ v) (σ₀ v)
    ∃ G : ℂ → ℂ, ∃ R : ℝ, 0 < R ∧ AnalyticOnNhd ℂ G (ball 0 R) ∧
      InjOn G (ball 0 R) ∧ G 0 = 0 ∧ 1 ≤ ‖deriv G 0‖ ∧ Unstable G ∧
      TendstoLocallyUniformlyOn Y G (L:Filter ι) (ball 0 R) ∧
      Tendsto (fun v ↦ deriv (Y v) 0) (L:Filter ι) (𝓝 (deriv G 0)) := by
  intro Y
  obtain ⟨A,v,F⟩ := FlightWindow.source b
  have u := one_pos.trans_le v
  have f := one_pos.trans_le t
  let d := (1/16)*η/(16*T*A)
  have p : 0 < d := by unfold d;positivity
  have W : BoundedOn (L:Filter ι) Y (ball 0 d) := by
    refine ⟨T+1,?_⟩
    filter_upwards [h _ one_pos] with i g x m
    exact lag_bound (F s g.1 (norm_nonneg _)) t g.2 le_rfl (mem_ball_zero_iff.mp m)
  have J : ball (0:ℂ) d ⊆ regularSet (L:Filter ι) Y :=
    fun _ m ↦ ⟨_,isOpen_ball.mem_nhds m,W⟩
  have U : Holomorphic (L:Filter ι) Y (ball 0 d) :=
    fun _ _ ↦ ⟨1,one_pos,Eventually.of_forall fun _ ↦ (lag_analytic _ _ _ _).mono (subset_univ _)⟩
  obtain ⟨G,a,V⟩ := regular_limit L U isOpen_ball J
  have K (z : ℂ) (m : z ∈ ball (0:ℂ) d) : Tendsto (fun i ↦ Y i z)
      (L:Filter ι) (𝓝 (G z)) := (V z m).comp tendsto_id tendsto_const_nhds
  have D := mem_ball_self (x:=(0:ℂ)) p
  have Z : G 0 = 0 := by
    apply tendsto_nhds_unique (K _ D)
    apply Metric.tendsto_nhds.mpr
    intro ε o
    filter_upwards [h _ (half_pos o)] with i g
    rw [dist_zero_right,show Y i = _ from rfl,lag_zero g.2.first.le]
    exact g.2.gap.trans_lt (half_lt_self o)
  have M := limit_unstable L s b t e p h (G:=G) (fun _ m ↦ V _ (mem_ball_zero_iff.mpr m))
  obtain ⟨r,q,I⟩ := M.univalent Z (a _ D)
  let R := min d r
  have P : 0 < R := lt_min p q
  have j : ball (0:ℂ) R ⊆ ball 0 d := ball_subset_ball (min_le_left _ _)
  have E : ∀ᶠ i in (L:Filter ι), AnalyticOnNhd ℂ (Y i) (ball 0 R) :=
    Eventually.of_forall fun _ ↦ (lag_analytic _ _ _ _).mono (subset_univ _)
  have A₀ := uniform E isOpen_ball (j.trans J) (f:=G) (fun z m ↦ K z (j m))
  exact ⟨G,R,P,a.mono j,I.mono (ball_subset_ball (min_le_right _ _)),Z,
    M.multiplier Z (a _ D),M,A₀,(A₀.deriv (E.mono fun _ w ↦ w.differentiableOn)
      isOpen_ball).tendsto_at (mem_ball_self P)⟩

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
