module

public import MandelbrotArea.RimReturnPlaneExchangeCircle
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
# Excluding an interval of bad radii using a moving circle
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
variable {S₀ : ℝ → ℕ → Prop}

/-- At each fixed resolution the circle condition need only hold
eventually. The required size of a return may depend on the resolution. -/
@[expose] public def Across (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (M : ℝ) :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in l, ∀ x : ℂ,
    closedBall x δ ⊆ patch c (κ₀ i) (1/δ) →
    ∃ t ∈ Icc (δ/2) δ, FreeCircle c (κ₀ i) M x t a

public structure Via (c : ℂ) (M : ℝ) (S₀ : ℝ → ℕ → Prop) : Prop where
  relax : ∀ {v w : ℝ} {k : ℕ}, v ≤ w → S₀ v k → S₀ w k
  circles : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ r a : ℝ, 0 < r ∧ 0 < a ∧ ∀ k : ℕ, S₀ r k →
    ∀ x : ℂ, closedBall x δ ⊆ patch c k (1/δ) →
    ∃ t ∈ Icc (δ/2) δ, FreeCircle c k M x t a

public theorem via_rings (p : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t) :
    Via c M (fun _ k ↦ Rings c k M Γ) :=
  ⟨fun _ g ↦ g,fun δ i a ↦ ⟨1,Γ δ,one_pos,p δ i a,fun _ h ↦ h δ i a⟩⟩

public theorem across_rings (p : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t)
    (v : ∀ i, Rings c (κ₀ i) M Γ) : Across l c κ₀ M :=
  fun δ i a ↦ ⟨Γ δ,p δ i a,Eventually.of_forall fun n ↦ v n δ i a⟩

public theorem crosses_via (L : Ultrafilter ι)
    (v : Across (L:Filter ι) c κ₀ M)
    (u : x ∈ domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)) (h : 0 < r) :
    ∃ t : ℝ, 0 ≤ t ∧ t < r ∧ ∀ z ∈ sphere x t,
      ¬ Blocked (L:Filter ι) c κ₀ (fun i ↦ reference c (κ₀ i) M) z := by
  obtain ⟨δ,i,a,s,E⟩ := under u h
  obtain ⟨a₀,y,V⟩ := v δ i a
  have R (j : ι) : ∃ t ∈ Icc (δ/2) δ,
      (∃ s ∈ Icc (δ/2) δ, FreeCircle c (κ₀ j) M x s a₀) → FreeCircle c (κ₀ j) M x t a₀ := by
    by_cases n : ∃ s ∈ Icc (δ/2) δ, FreeCircle c (κ₀ j) M x s a₀
    · obtain ⟨t,m,q⟩ := n
      exact ⟨t,m,fun _ ↦ q⟩
    exact ⟨δ,⟨by linarith only [i],le_rfl⟩,fun q ↦ (n q).elim⟩
  choose ρ b c₁ using R
  have J : Icc (δ/2) δ ∈ L.map ρ := Ultrafilter.mem_map.mpr (Eventually.of_forall b)
  obtain ⟨t,g,w⟩ := isCompact_Icc.ultrafilter_le_nhds' _ J
  rw [Ultrafilter.coe_map] at w
  have f : Tendsto ρ (L:Filter ι) (𝓝 t) := w
  have k := (half_pos i).trans_le g.1
  refine ⟨t,k.le,g.2.trans_lt s,?_⟩
  intro z m H
  obtain ⟨j,u',d,b'⟩ := ((E.mp (V.mono fun _ f h₀ ↦ f x h₀)).and ((Metric.tendsto_nhds.mp f _ (half_pos y)).and
    (H _ _ (half_pos y) y))).exists
  exact b' ((c₁ j u').nearby k m ((half_pos i).le.trans (b j).1) d)

public theorem crosses (L : Ultrafilter ι)
    (p : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t)
    (v : ∀ i, Rings c (κ₀ i) M Γ)
    (u : x ∈ domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)) (h : 0 < r) :
    ∃ t : ℝ, 0 ≤ t ∧ t < r ∧ ∀ z ∈ sphere x t,
      ¬ Blocked (L:Filter ι) c κ₀ (fun i ↦ reference c (κ₀ i) M) z := by
  exact crosses_via L (across_rings p v) u h

public theorem unobstructed_via (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {κ₀ : ι → ℕ} {Z₀ : ι → ℂ → ℂ} {V₁ P₀ : ι → ℂ}
      {M : ℝ},
      (∀ i, ‖critical (κ₀ i) c‖ < δ) → Tested c κ₀ (L:Filter ι) Z₀ B →
      Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0) →
      Holomorphic (L:Filter ι) (forms c κ₀ Z₀) (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)) →
      1 ≤ M → (∀ i, V₁ i ∈ patch c (κ₀ i) M) →
      (∀ i, P₀ i ∈ patch c (κ₀ i) (2*M)) →
      (∀ i, 1 ≤ ‖forms c κ₀ Z₀ i (P₀ i)‖) →
      (∀ i, ∀ z ∈ patch c (κ₀ i) (2*M), ‖forms c κ₀ Z₀ i z‖ ≤ 1) →
      Across (L:Filter ι) c κ₀ M → False := by
  obtain ⟨δ,p,q⟩ := band L s h b
  refine ⟨δ,p,?_⟩
  intro κ₀ Z₀ V₁ P₀ M d T i a y j m l w f
  obtain ⟨x,u,r,o,_,E⟩ := q d T i a y j m l w
  obtain ⟨t,t₀,t₁,K⟩ := crosses_via L f u o
  obtain ⟨z,e,H⟩ := E t t₀ t₁
  exact K z e H

public theorem unobstructed (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {κ₀ : ι → ℕ} {Z₀ : ι → ℂ → ℂ} {V₁ P₀ : ι → ℂ}
      {M : ℝ} {Γ : ℝ → ℝ},
      (∀ i, ‖critical (κ₀ i) c‖ < δ) → Tested c κ₀ (L:Filter ι) Z₀ B →
      Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0) →
      Holomorphic (L:Filter ι) (forms c κ₀ Z₀) (domain (L:Filter ι) c κ₀ (fun i ↦ κ₀ i+1)) →
      1 ≤ M → (∀ i, V₁ i ∈ patch c (κ₀ i) M) →
      (∀ i, P₀ i ∈ patch c (κ₀ i) (2*M)) →
      (∀ i, 1 ≤ ‖forms c κ₀ Z₀ i (P₀ i)‖) →
      (∀ i, ∀ z ∈ patch c (κ₀ i) (2*M), ‖forms c κ₀ Z₀ i z‖ ≤ 1) →
      (∀ t, 0 < t → t ≤ 1 → 0 < Γ t) → (∀ i, Rings c (κ₀ i) M Γ) → False := by
  obtain ⟨δ,e,F⟩ := unobstructed_via L s h b
  refine ⟨δ,e,?_⟩
  intro κ₀ Z₀ V₁ P₀ M Γ d T i a y j m l w v f
  exact F d T i a y j m l w (across_rings v f)

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
