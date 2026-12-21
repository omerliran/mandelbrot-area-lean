module

public import MandelbrotArea.RimReturnPlaneRootChoice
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
# A separated precritical test point at every shielded return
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
open Rescaling.Span
namespace Twin

/-- A separated test point for every shielded prefix. -/
public theorem shielded (b : 1 ≤ B) :
    ∃ K d δ : ℝ, 1 ≤ K ∧ 0 < d ∧ 0 < δ ∧
    ∀ {c : ℂ} {k : ℕ}, InfiniteReturns c → Shielded c k B →
      ∃ x, ‖x‖ ≤ K ∧ Punctured.separated c k (k+1) x δ ∧ Root c k K d x := by
  obtain ⟨K,h,H⟩ := FlightPressure.entry b (le_refl 1)
  have e := one_pos.trans_le b
  have p := one_pos.trans_le scale_one
  let d := Real.sqrt (1/(B*scaleCost))
  have t : 0 < d := by unfold d; positivity
  obtain ⟨δ,u,F⟩ := choose h t
  refine ⟨K,d,δ,h,t,u,?_⟩
  intro c k s w
  obtain ⟨n,G,y,v,m,_⟩ := H s w
  have T : ∀ j ≤ k, d*‖critical k c‖ ≤ ‖critical j c‖ :=
    fun _ J => floor s e (protects w le_rfl) J
  obtain ⟨x,q,X,Y⟩ := F s m m.time T
  exact ⟨x,X,Y,n,G,y,v,m,q,fun _ J => T _ (J.trans m.time)⟩

/-- No collision or lower bound on the dynamical derivative is
needed to obtain the test point in the open clear set. -/
public theorem select_root (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (h : ∀ᶠ a in (L:Filter ι), Shielded c (κ₀ a) B) :
    ∃ (K d : ℝ) (X : ι → ℂ) (x : ℂ), 1 ≤ K ∧ 0 < d ∧
      Tendsto X (L:Filter ι) (𝓝 x) ∧ x ∈ Reach.clear (L:Filter ι) c κ₀ ∧
      ∀ᶠ a in (L:Filter ι), Shielded c (κ₀ a) B ∧ Root c (κ₀ a) K d (X a) := by
  obtain ⟨K,d,δ,v,p,r,A⟩ := shielded b
  let Good (a : ι) (x : ℂ) := ‖x‖ ≤ K ∧ Punctured.separated c (κ₀ a) (κ₀ a+1) x δ ∧
    Shielded c (κ₀ a) B ∧ Root c (κ₀ a) K d x
  have M : ∀ᶠ a in (L:Filter ι), ∃ x, Good a x := by
    filter_upwards [h] with a f
    obtain ⟨x,y,q,X⟩ := A s f
    exact ⟨x,y,q,f,X⟩
  let X (a : ι) : ℂ := if v : ∃ x, Good a x then v.choose else 0
  have Q : ∀ᶠ a in (L:Filter ι), Good a (X a) := M.mono fun a E ↦ by
    simpa only [X,dite_eq_left E] using E.choose_spec
  have W : closedBall (0:ℂ) K ∈ L.map X :=
    Ultrafilter.mem_map.mpr (Q.mono fun _ F ↦ mem_closedBall_zero_iff.mpr F.1)
  obtain ⟨x,_,g⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ W
  rw [Ultrafilter.coe_map] at g
  have u : Tendsto X (L:Filter ι) (𝓝 x) := g
  refine ⟨K,d,X,x,v,p,u,⟨δ/2,half_pos r,?_⟩,Q.mono fun _ F ↦ F.2.2⟩
  filter_upwards [Q,u.eventually (ball_mem_nhds x (half_pos r))] with a F P
  apply F.2.1.shrink
  rw [dist_comm]
  linarith only [mem_ball.mp P]
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
