module

public import MandelbrotArea.RimReturnPlanePunctureBoundary
public import MandelbrotArea.RimReturnPlanePunctureZero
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
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.OpenMapping

/-!
# A single marked critical value outside the exceptional set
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
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
/-- Marked values of entire even maps satisfying the common pullback law. -/
@[expose] public def criticalValues (H : ℂ → ℂ) (O : Set ℂ) : Set ℂ :=
  {x | ∃ f : ℂ → ℂ, ∃ a b : ℂ, Law f H univ O a ∧ (∀ z, f (-z) = f z) ∧
    deriv f 0 = 0 ∧ f 0 ≠ 0 ∧ f b = 0 ∧ f 0 = x}

public theorem direct_value [l.NeBot] (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : ∀ i, Shielded c (κ₀ i) B) (j : Passage c κ₀ ν₀ P₀ V₁ Y G p v l K)
    (k : IsOpen O) (w : (Oᶜ).Countable) (h : AnalyticOnNhd ℂ H O) (n : ¬ EqOn H 0 O)
    (o : IsOpen V₀) (r : V₀.Nonempty) (d : V₀ ⊆ ball 0 1)
    (e : Direct G H v V₀) : v*p ∈ criticalValues H O := by
  let L := Ultrafilter.of l
  let Z := returns c κ₀ ν₀
  let W := sheet (L:Filter ι) Z
  have A := returns_entire c κ₀ ν₀
  obtain ⟨f,g,C⟩ := sheet_limit L A
  have q : p ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr j.inside
  have S₀ : Span G v (ball 0 1) univ :=
    ⟨isOpen_ball,(convex_ball _ _).isPreconnected,⟨p,q,j.zero⟩,
      j.family.analytic,j.family.injective,subset_univ _,mapsTo_univ _ _⟩
  have J : 0 ∈ region G (ball 0 1) := ⟨p,q,by simpa using j.zero⟩
  have T (y : ℂ) (m : y ∈ ball (0:ℂ) 1) (z : ℂ) (k : z^2 = G y) :
      Tendsto (fun a : ι × ℂ ↦ Z a.1 a.2) ((L:Filter ι) ×ˢ 𝓝 z) (𝓝 (v*y)) :=
    (normalized s j m k).mono_left (Filter.prod_mono_left _ (Ultrafilter.of_le l))
  have R : region G (ball 0 1) ⊆ W := by
    refine S₀.through.subset_connectedComponentIn J ?_
    rintro z ⟨y,m,k⟩
    exact bounded_of_limit (T y m z k.symm)
  have M : Matches f G v (ball 0 1) :=
    fun y m z k ↦ tendsto_nhds_unique (C z (R ⟨y,m,k.symm⟩)).1 (T y m z k)
  have a := norm_pos_iff.mp (one_pos.trans_le j.scale)
  have N : G 0 ≠ 0 := by
    have z := shield_size s t j
    intro k
    exact (zero_lt_one : (0:ℝ) < 1).not_ge (by simpa [k] using z)
  have P : (0:ℂ)^2 = G p := by simp [j.zero]
  have y₀ : f 0 = v*p := M _ q _ P
  have u : f 0 ≠ 0 := by
    rw [y₀]
    exact mul_ne_zero a (fun z ↦ N (z ▸ j.zero))
  obtain ⟨b₀,z⟩ := IsAlgClosed.exists_pow_nat_eq (G 0) (by decide : 0 < (2:ℕ))
  have i : (0:ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have m : f b₀ = 0 := (M _ i _ z).trans (mul_zero _)
  have V : SheetMap f W := ⟨sheet_open,isPreconnected_connectedComponentIn,g,
    0,R J,b₀,R ⟨_,i,z.symm⟩,fun q ↦ u (q.trans m)⟩
  obtain ⟨a₀,H₀⟩ := chart_law V ⟨k,w,h,n⟩ S₀ a M R o r d e
  have U := continuation L s b t (fun i ↦ (j.marker i).time) H₀ C
  have g := U.sheetMap.hol
  have A := match_slope S₀ a M q P (g 0 (mem_univ _))
  rw [mul_zero,zero_mul] at A
  have f₀ := (mul_eq_zero.mp A).resolve_left (S₀.deriv_ne q)
  have l : ∀ z, f (-z) = f z := by
    have b : AnalyticOnNhd ℂ (fun z ↦ f (-z)) univ :=
      fun z _ ↦ (g _ (mem_univ _)).comp (analyticAt_id.neg (x:=z))
    suffices EqOn (fun z ↦ f (-z)) f univ from fun z ↦ this (mem_univ z)
    apply b.eqOn_of_preconnected_of_eventuallyEq g isPreconnected_univ (mem_univ 0)
    filter_upwards [(S₀.opened Subset.rfl S₀.source).mem_nhds J] with z w
    obtain ⟨u,i,L⟩ := w
    change G u = z^2 at L
    exact (M u i _ ((neg_sq z).trans L.symm)).trans (M u i z L.symm).symm
  exact ⟨f,a₀,b₀,U,l,f₀,u,m,y₀⟩

/-- A single passage suffices. The form is allowed to have singularities
on any closed countable set missing the marked critical value. -/
public theorem direct_zero [l.NeBot] (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : ∀ i, Shielded c (κ₀ i) B) (j : Passage c κ₀ ν₀ P₀ V₁ Y G p v l K)
    (k : IsOpen O) (w : (Oᶜ).Countable) (h : AnalyticOnNhd ℂ H O) (y : v*p ∈ O)
    (o : IsOpen V₀) (r : V₀.Nonempty) (d : V₀ ⊆ ball 0 1)
    (e : Direct G H v V₀) : EqOn H 0 O := by
  by_contra n
  obtain ⟨f,a,b₀,L,v₀,t₀,u,m,Z⟩ := direct_value s b t j k w h n o r d e
  exact L.impossible v₀ t₀ u m (by rwa [Z])

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
