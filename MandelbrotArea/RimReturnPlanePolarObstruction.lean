module

public import MandelbrotArea.RimReturnPlanePolarPeak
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
# A failed estimate retains all the bounded multiplicity disk tests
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
namespace Polar
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

/-- A failed estimate for rational fields also preserves the disk bounds at the frontier. -/
public theorem obstruction_data (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B)
    (v : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (m : 1 ≤ M) (w : ∀ᶠ i in (L:Filter ι), S ⊆ patch c (κ₀ i) M)
    (n : ¬∃ R : ℝ, 2*M ≤ R ∧ ∀ᶠ i in (L:Filter ι), Bound c (κ₀ i) M R) :
    ∃ (k : ι → ℕ) (Z : ι → ℂ → ℂ), k =ᶠ[(L:Filter ι)] κ₀ ∧
      Tested c k (L:Filter ι) Z B ∧
      Holomorphic (L:Filter ι) (forms c k Z) (Reach.clear (L:Filter ι) c k) ∧
      Protected (L:Filter ι) c κ₀ S (regularSet (L:Filter ι) (forms c k Z)) := by
  obtain ⟨δ,p,K⟩ := visible L s h b
  obtain ⟨D,d,u⟩ := peaks L s q m n
  obtain ⟨j,e,g⟩ := retract (u.and (v.and (w.and (q.eventually (gt_mem_nhds p)))))
  let k := κ₀ ∘ j
  have z : k =ᶠ[(L:Filter ι)] κ₀ := e.fun_comp _
  have f : Tendsto j (L:Filter ι) (L:Filter ι) := tendsto_id.congr' e.symm
  have l : Tendsto (fun i ↦ ‖critical (k i) c‖) (L:Filter ι) (𝓝 0) := q.comp f
  choose Z y x F A Y P U X F₀ using fun i ↦ (g i).1
  have T : Tested c k (L:Filter ι) Z B :=
    ⟨fun i ↦ (g i).2.1,fun i ↦ 1/D (j i),tendsto_const_nhds.div_atTop (d.comp f),F⟩
  have a : Holomorphic (L:Filter ι) (forms c k Z) (Reach.clear (L:Filter ι) c k) :=
    on_windows (ν₀:=fun i ↦ k i + 1) (r₁:=D ∘ j) (Eventually.of_forall A) (d.comp f)
  have r : ∀ᶠ i in (L:Filter ι), ∀ x ∈ patch c (k i) (2*M), ‖forms c k Z i x‖ ≤ 1 :=
    Eventually.of_forall U
  have t : S ⊆ regularSet (L:Filter ι) (forms c k Z) := by
    intro y H
    exact seed L m r (Eventually.frequently (Eventually.of_forall fun i ↦
      ⟨y,(g i).2.2.1 H,by rw [dist_self];have := one_pos.trans_le m;positivity⟩))
  have start := started (V₁:=x) L m r X
  have y₀ := one_pos.trans_le m
  obtain ⟨o,_,R,R₀,E,V⟩ := K (fun i ↦ (g i).2.2.2) T a
    (by positivity : 0 < 2*M) Y P start
  obtain ⟨x₀,x₁,x₂,x₃⟩ := V (R/2) (half_pos R₀) (half_lt_self R₀)
  have tr : Trace (L:Filter ι) c κ₀ (forms c k Z) := by
    intro M₀ m₀
    filter_upwards [z,(d.comp f).eventually (eventually_ge_atTop M₀)] with i b₀ b₁
    rw [← b₀]
    obtain ⟨H,g,H₀⟩ := F₀ i
    exact ⟨H,g,fun _ n ↦ H₀ (larger (one_pos.trans_le m₀) b₁ n)⟩
  have f₀ : ∀ᶠ i in (L:Filter ι), ∀ z ∈ S, ‖forms c k Z i z‖ ≤ 1 := by
    apply Eventually.of_forall
    intro i y h₀
    exact U i _ (larger y₀ (by linarith only [m] : M ≤ 2*M) ((g i).2.2.1 h₀))
  refine ⟨k,Z,z,T,a,protect tr m ((wall_of_visible L s T l a m r t ?_).reindex z) w f₀⟩
  exact ⟨x₀,E (closedBall_subset_closedBall (half_lt_self R₀).le
    (sphere_subset_closedBall x₁)),by rw [regularSet_open.frontier_eq]; exact ⟨x₂,x₃⟩⟩

public theorem obstruct (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B)
    (v : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (m : 1 ≤ M) (w : ∀ᶠ i in (L:Filter ι), S ⊆ patch c (κ₀ i) M)
    (n : ¬∃ R : ℝ, 2*M ≤ R ∧ ∀ᶠ i in (L:Filter ι), Bound c (κ₀ i) M R) :
    ∃ W, Protected (L:Filter ι) c κ₀ S W := by
  obtain ⟨k,Z,_,_,_,W⟩ := obstruction_data L s h b v q m w n
  exact ⟨_,W⟩

end Polar

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
