module

public import MandelbrotArea.RimReturnPlaneFlightExclusion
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
# Coverage from a single totally disconnected postcritical limit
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
/-- Upper approximation by a fixed closed totally disconnected set suffices for
the holomorphic bound on all larger windows. -/
public theorem near_access {U : Set ℂ} (c : ℂ) (M₀ : ℝ)
    (closedU : IsClosed U) (t : IsTotallyDisconnected U) : Access c M₀ (Near c U) := by
  refine ⟨fun e v ↦ v.relax e,?_⟩
  intro B M s h b n l
  have p := n.trans l
  let L := Ultrafilter.of (atTop:Filter ℝ)
  obtain ⟨δ,u,K⟩ := disconnected_exclusion L s h b
  by_contra! V
  let D := fun x : ℝ ↦ max x (2*M)
  have d : Tendsto D (L:Filter ℝ) atTop :=
    (tendsto_atTop_mono (f:=id) (fun x ↦ le_max_left x (2*M)) tendsto_id).mono_left
      (Ultrafilter.of_le _)
  have i (x : ℝ) : 0 < D x := lt_of_lt_of_le (by linarith only [p]) (le_max_right _ _)
  choose k F X w a e j v y A g E using fun x ↦ V (min δ (1/D x)) (D x)
    (lt_min u (one_div_pos.mpr (i x))) (le_max_right _ _)
  choose Z z P J N S R using fun x ↦ normalize p (le_max_right _ _) (v x) (y x) (A x) (g x) (E x)
  have small : Tendsto (fun x ↦ ‖critical (k x) c‖) (L:Filter ℝ) (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ (a x).le.trans (min_le_right _ _))
      (tendsto_const_nhds.div_atTop d)
  have T : Tested c k (L:Filter ℝ) Z B :=
    ⟨e,fun x ↦ 1/D x,tendsto_const_nhds.div_atTop d,P⟩
  have b₀ : Holomorphic (L:Filter ℝ) (forms c k Z) (domain (L:Filter ℝ) c k (fun x ↦ k x+1)) :=
    on_windows (ν₀:=fun x ↦ k x+1) (Eventually.of_forall J) d
  have E (r : ℝ) (a : 0 < r) : ∀ᶠ x in (L:Filter ℝ), Near c U r (k x) := by
    have W : Tendsto (fun x ↦ 1/D x) (L:Filter ℝ) (𝓝 0) := tendsto_const_nhds.div_atTop d
    filter_upwards [W.eventually (ge_mem_nhds a)] with x s
    exact (j x).relax ((min_le_right _ _).trans s)
  have v₀ := near_subset closedU E
  exact K (fun x ↦ (a x).trans_le (min_le_left _ _)) T small b₀ p g N S R
    (fun D m ↦ t D (m.trans v₀))

/-- The total disconnectedness test does not restrict projections of the limiting orbit. -/
public theorem disconnected_coverage (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < R) (h : IsTotallyDisconnected (postLimit (L:Filter ι) c κ₀))
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι), Trial c B T R N ε (κ₀ i)) : Ample c := by
  apply trial_coverage s b t p (near_access c 1 post_closed h) (N:=N)
  intro ε v
  obtain ⟨i,a,j⟩ := ((w _ v).and_eventually (near_eventually L c κ₀ v)).exists
  exact ⟨κ₀ i,j,a⟩

public theorem interior_disconnected {u : ℕ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < R)
    (h : IsTotallyDisconnected (postLimit (L:Filter ι) c κ₀))
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u ε (κ₀ i)) : Ample c := by
  obtain ⟨d,J,y,F⟩ := InteriorTrial.reduce u s b t e p
  exact disconnected_coverage (N:=J) L s b t y h fun ε z ↦ (w _ z).mono (fun _ ↦ F)

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
