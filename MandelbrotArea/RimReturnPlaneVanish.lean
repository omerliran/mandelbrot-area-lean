module

public import MandelbrotArea.RimReturnPlaneGuard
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
# A single passage excludes every nonzero entire limiting differential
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
/-- No hypothesis on analytic continuation of the forward limit. A direct
identity on an arbitrary nonempty open subchart is enough. -/
public theorem direct_zero [l.NeBot] (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : ∀ i, Shielded c (κ₀ i) B) (j : Passage c κ₀ ν₀ P₀ V₁ Y G p v l K)
    (h : AnalyticOnNhd ℂ H univ)
    (o : IsOpen V₀) (r : V₀.Nonempty) (d : V₀ ⊆ ball 0 1)
    (e : Direct G H v V₀) : H = 0 := by
  by_contra n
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
  obtain ⟨u,v₀,B₀⟩ := transport S₀ a M R isPreconnected_connectedComponentIn g h n o r d e
  have F : Flow W f H u := ⟨sheet_open,g,h,n,v₀,B₀⟩
  have Y₁ := sheet_clear L s b t (fun i ↦ (j.marker i).time) F C
  have P := F.plane Y₁ (sheet_fills A) isPreconnected_connectedComponentIn (R J)
  have g₀ : AnalyticOnNhd ℂ f univ := P ▸ (show AnalyticOnNhd ℂ f W from g)
  have N : G 0 ≠ 0 := by
    have z := shield_size s t j
    intro k
    exact (zero_lt_one : (0:ℝ) < 1).not_ge (by simpa [k] using z)
  exact n (extension S₀ a (mem_ball_self one_pos) N M g₀ h o r d e)

/-- A vanishing-defect sequence cannot have a nonzero entire limit on
an open dense set and at a punctured neighborhood of the origin. -/
public theorem vanish [l.NeBot] (s : InfiniteReturns c)
    (b : 1 ≤ B) (k : 1 ≤ K) (T : Tested c κ₀ l Z₀ B)
    (a : Passage c κ₀ ν₀ P₀ V₁ Y G p v l K)
    (h : AnalyticOnNhd ℂ H univ)
    (o : IsOpen U) (u : Dense U) (m : 0 < t)
    (w : ∀ x : ℂ, (0 < ‖x‖ ∧ ‖x‖ < t) ∨ x ∈ U →
      Regular l (forms c κ₀ Z₀) H x) : H = 0 := by
  obtain ⟨_,O,P,F,Q⟩ := detected s b k T a isOpen_ball (mem_ball_zero_iff.mpr a.inside)
    Subset.rfl o u m w
  exact direct_zero s b T.shield a h O P F Q

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
