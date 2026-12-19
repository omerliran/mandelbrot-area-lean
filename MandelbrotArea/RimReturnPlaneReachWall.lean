module

public import MandelbrotArea.RimReturnPlaneReachFrontier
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
# Geometric obstructions forced at a frontier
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

@[expose] public def clear (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) :=
  domain l c κ₀ (fun i ↦ κ₀ i+1)

/-- A necessary obstruction expressed only in terms of the dynamics
and planar topology. No field or growth bound occurs in the statement. -/
public structure Wall (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (S W : Set ℂ) : Prop where
  opened : IsOpen W
  inside : S ⊆ W
  meets : (clear l c κ₀ ∩ frontier W).Nonempty
  blocked : frontier W ⊆ uncovered S (postLimit l c κ₀) (clear l c κ₀)
  avoids : ∀ z ∈ clear l c κ₀, z ∈ frontier W → z ∉ reaches l c κ₀ W
  maximum : ∀ K ⊆ clear l c κ₀, IsCompact K → frontier K ⊆ W → interior K ⊆ W
  thick : ∀ O ⊆ clear l c κ₀, IsOpen O → IsPreconnected O → (O ∩ W).Nonempty →
    ¬ O ⊆ W → ∃ x ∈ O, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ O ∧
      ∀ t : ℝ, 0 < t → t < r → (sphere x t ∩ frontier W).Nonempty

public lemma partial_limit (h : κ₀ =ᶠ[l] ν₀) :
    clear l c κ₀ ⊆ clear l c ν₀ ∧ postLimit l c κ₀ ⊆ postLimit l c ν₀ ∧
    reaches l c κ₀ W ⊆ reaches l c ν₀ W := by
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨r,p,e⟩
    refine ⟨r,p,?_⟩
    filter_upwards [e,h] with i u v
    simpa only [v] using u
  · intro x p ε d
    filter_upwards [p ε d,h] with i u v
    simpa only [v] using u
  rintro x ⟨S,s,k,r,p,v⟩
  refine ⟨S,s,k,r,p,?_⟩
  filter_upwards [v,h] with i u w
  simpa only [w] using u

public theorem Wall.reindex (h : Wall l c κ₀ S W) (eq : κ₀ =ᶠ[l] ν₀) :
    Wall l c ν₀ S W := by
  obtain ⟨a,b,_⟩ := partial_limit (c:=c) (W:=W) eq
  obtain ⟨x,y,z⟩ := partial_limit (c:=c) (W:=W) eq.symm
  have i := a.antisymm x
  have j := b.antisymm y
  have m := h.blocked
  rw [i,j] at m
  exact ⟨h.opened,h.inside,h.meets.mono (inter_subset_inter_left _ a),m,
    fun _ u v g ↦ h.avoids _ (x u) v (z g),
    fun K e ↦ h.maximum K (e.trans x),fun O e ↦ h.thick O (e.trans x)⟩

public theorem wall_of_visible (L : Ultrafilter ι) (s : InfiniteReturns c)
    (T : Tested c κ₀ (L:Filter ι) Z₀ B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (a : Holomorphic (L:Filter ι) (forms c κ₀ Z₀) (clear (L:Filter ι) c κ₀))
    (p : 1 ≤ M) (h : ∀ᶠ i in (L:Filter ι), ∀ z ∈ patch c (κ₀ i) (2*M),
      ‖forms c κ₀ Z₀ i z‖ ≤ 1)
    (f : S ⊆ regularSet (L:Filter ι) (forms c κ₀ Z₀))
    (g : (clear (L:Filter ι) c κ₀ ∩ frontier (regularSet (L:Filter ι) (forms c κ₀ Z₀))).Nonempty) :
    Wall (L:Filter ι) c κ₀ S (regularSet (L:Filter ι) (forms c κ₀ Z₀)) := by
  refine ⟨regularSet_open,f,g,frontier_uncovered L s T q Subset.rfl Subset.rfl a p h f,
    fun _ d b ↦ frontier_excluded L s T q a d b,?_,?_⟩
  · intro K b k i z j
    exact fill_compact (compact_analytic a k b) k j i
  intro O e d u m b
  obtain ⟨x,i,r,y,w,v⟩ := Exchange.interval (D:=O) (fun _ j ↦ a _ (e j)) d u m b
  refine ⟨x,i,r,y,w,fun t a b ↦ ?_⟩
  obtain ⟨z,f,h,g⟩ := v t a b
  exact ⟨z,f,by rw [regularSet_open.frontier_eq]; exact ⟨h,g⟩⟩

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
