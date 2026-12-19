module

public import MandelbrotArea.RimReturnPlaneContinuationSeparate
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
# Finiteness of fixed contacts for cleared returns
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
namespace Continuation
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

/-- Compactness and analytic rigidity turn separation into finiteness of
fixed points, without any restriction on the set of possible durations. -/
public lemma finite_of_separated {P : (ℂ → ℂ) → Prop}
    (f : ∀ G, P G → Family G K)
    (t : ∃ ε : ℝ, 0 < ε ∧ ∀ {G H : ℂ → ℂ}, P G → P H → Close G H ε →
      EqOn G H (closedBall 0 (1/2)))
    (n : ∀ G, P G → ¬EqOn G (Target o d) (ball 0 1)) :
    {z ∈ closedBall (0:ℂ) (1/2) | ∃ G, P G ∧ G z = Target o d z}.Finite := by
  let S := {z ∈ closedBall (0:ℂ) (1/2) | ∃ G, P G ∧ G z = Target o d z}
  by_contra! B
  have : Infinite S := infinite_coe_iff.mpr B
  let L := Ultrafilter.of (cofinite:Filter S)
  let Z : S → ℂ := Subtype.val
  choose Y g j using fun x : S ↦ x.property.2
  have q := fun x ↦ f _ (g x)
  obtain ⟨G,_,_,U⟩ := family_limit L q
  obtain ⟨ε,b,V⟩ := t
  obtain ⟨x,u⟩ := (U _ (half_pos b)).exists
  have D : ∀ᶠ y in (L:Filter S), Y x (Z y) = Target o d (Z y) := by
    filter_upwards [U _ (half_pos b)] with y v
    have C := V (g x) (g y) ((u.symm.trans v).increase (by linarith))
    exact (C y.property.1).trans (j y)
  have F : closedBall (0:ℂ) (1/2) ∈ L.map Z :=
    Ultrafilter.mem_map.mpr (Eventually.of_forall fun y ↦ y.property.1)
  obtain ⟨z,z₀,z₁⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ F
  rw [Ultrafilter.coe_map] at z₁
  have W : Tendsto Z (L:Filter S) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨z₁,?_⟩
    by_cases m : z ∈ S
    · exact ((eventually_cofinite_ne (⟨z,m⟩:S)).filter_mono
        (Ultrafilter.of_le _)).mono (fun _ l t ↦ l (Subtype.ext t))
    exact Eventually.of_forall fun y t ↦ m ((show Z y = z from t) ▸ y.property)
  apply n _ (g x)
  exact (q x).analytic.eqOn_of_preconnected_of_frequently_eq
    ((target_analytic o d).mono (subset_univ _)) (convex_ball _ _).isPreconnected
    (closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1) z₀) (W.frequently D.frequently)

@[expose] public def contacts (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (o : ℂ) (d A : ℝ) :=
  {z ∈ closedBall (0:ℂ) (1/2) | ∃ G, limitChart l c κ₀ o d (size o d) A G ∧
    G z = Target o d z}

public theorem finite [l.NeBot] (s : apart l c κ₀ o d (size o d) A)
    (p : 0 < d) (w : d ≤ ‖o‖) : (contacts l c κ₀ o d A).Finite := by
  apply finite_of_separated (fun _ t ↦ t.1) (apart_limits s)
  intro G g j
  obtain ⟨ε,b,m⟩ := s
  obtain ⟨i,E,n,t,H,F,Z⟩ := (m.and (g.2 ε b)).exists
  obtain ⟨q,e⟩ := size_target o p
  have T : Safe c (critical (κ₀ i) c) o d (size o d) A 0 (Target o d) :=
    ⟨target_family e q (w.trans q) p,fun _ _ ↦ rfl,fun _ r ↦ (Nat.not_lt_zero _ r).elim⟩
  have V : Close (Target o d) H ε := by
    intro z u
    rw [← j (mem_ball_zero_iff.mpr (show ‖z‖ < 1 by linarith))]
    exact Z z u
  exact t.ne (E T F V).1

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
