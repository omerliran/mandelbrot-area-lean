module

public import MandelbrotArea.RimReturnPlaneFlightLocal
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
# Propagation through one region of the complement of the limiting critical orbit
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
/-- Local finiteness of the blocked positions prevents a frontier from crossing
this region. A single seed of regularity suffices. -/
public theorem Region.propagate (L : Ultrafilter ι) (s : InfiniteReturns c)
    (T : Tested c κ₀ (L:Filter ι) Z₀ B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (g : Region O) (j : O ⊆ (postLimit (L:Filter ι) c κ₀)ᶜ)
    (e : O ⊆ domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1))
    (a : Holomorphic (L:Filter ι) (forms c κ₀ Z₀) (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)))
    (p : 1 ≤ M) (h : ∀ᶠ i in (L:Filter ι), ∀ z ∈ patch c (κ₀ i) (2*M),
      ‖forms c κ₀ Z₀ i z‖ ≤ 1)
    (m : (O ∩ regularSet (L:Filter ι) (forms c κ₀ Z₀)).Nonempty) :
    O ⊆ regularSet (L:Filter ι) (forms c κ₀ Z₀) := by
  by_contra w
  obtain ⟨x,u,r,v,U,H⟩ := Exchange.interval (D:=O) (fun _ k ↦ a _ (e k)) g.opened g.connected.2 m w
  obtain ⟨r₀,l,J⟩ := e u
  have y := norm_pos_iff.mp (l.trans_le J.exists.choose_spec.1)
  obtain ⟨R,b,F⟩ := g.blocked_finite L s q j u y (fun i ↦ reference c (κ₀ i) M)
  apply (Set.Ioo_infinite (lt_min v b)).not_finite
  refine (F.image (fun z ↦ dist z x)).subset ?_
  rintro t ⟨i,k⟩
  obtain ⟨z,f,d,n⟩ := H t i (k.trans_le (min_le_left _ _))
  have z₁ := U (closedBall_subset_closedBall (k.le.trans (min_le_left _ _))
    (sphere_subset_closedBall f))
  exact ⟨z,⟨mem_ball.mpr ((mem_sphere.mp f).trans_lt (k.trans_le (min_le_right _ _))),
    blocked L s T q a (e z₁) d n p h⟩,mem_sphere.mp f⟩

public lemma compact_analytic (a : Holomorphic l Y D) (k : IsCompact S) (u : S ⊆ D) :
    ∀ᶠ i in l, AnalyticOnNhd ℂ (Y i) S := by
  refine k.induction_on (p:=fun U ↦ ∀ᶠ i in l, AnalyticOnNhd ℂ (Y i) U)
    (Eventually.of_forall fun _ _ m ↦ m.elim)
    (fun _ _ v g ↦ g.mono fun _ h ↦ h.mono v) ?_ ?_
  · intro U V b c
    filter_upwards [b,c] with i j w z f
    exact f.elim (j z) (w z)
  intro z m
  obtain ⟨r,p,b⟩ := a _ (u m)
  exact ⟨_,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ p),b⟩

/-- Compact neighborhoods in the analytic domain can have arbitrary shape,
including any number of holes. -/
@[expose] public def Encloses (O D : Set ℂ) :=
  ∀ x ∈ D, ∃ K ⊆ D, IsCompact K ∧ x ∈ interior K ∧ frontier K ⊆ O

public theorem Encloses.extend (h : Encloses O D) (a : Holomorphic l Y D)
    (g : O ⊆ regularSet l Y) : D ⊆ regularSet l Y := by
  intro x m
  obtain ⟨K,b,k,i,v⟩ := h x m
  exact fill_compact (compact_analytic a k b) k i (v.trans g)

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
