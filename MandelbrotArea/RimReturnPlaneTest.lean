module

public import MandelbrotArea.RimReturnPlaneExtension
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
# The obstruction from an entire normalized forward limit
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
public theorem test [l.NeBot] (s₀ : InfiniteReturns c)
    (b₀ : 1 ≤ B) (k₀ : 1 ≤ K) (T₀ : Tested c κ₀ l Z₀ B)
    (a₀ : Passage c κ₀ ν₀ P₀ V₁ Y G p v l K)
    (h : AnalyticOnNhd ℂ H univ)
    (o : IsOpen U) (u : Dense U) (m : 0 < t)
    (w : ∀ x : ℂ, (0 < ‖x‖ ∧ ‖x‖ < t) ∨ x ∈ U →
      Regular l (forms c κ₀ Z₀) H x)
    (g : AnalyticOnNhd ℂ f univ)
    (j : Matches f G v (ball 0 1)) : H = 0 := by
  have p₀ := mem_ball_zero_iff.mpr a₀.inside
  obtain ⟨V,A,P,F,Q⟩ := detected s₀ b₀ k₀ T₀ a₀ isOpen_ball p₀ Subset.rfl o u m w
  have S₀ : Span G v (ball 0 1) univ :=
    ⟨isOpen_ball,(convex_ball _ _).isPreconnected,⟨p,p₀,a₀.zero⟩,
      a₀.family.analytic,a₀.family.injective,subset_univ _,mapsTo_univ _ _⟩
  have d := norm_pos_iff.mp (one_pos.trans_le a₀.scale)
  have e : G 0 ≠ 0 := by
    have z := root_size s₀ T₀ a₀
    intro q
    exact (zero_lt_one : (0:ℝ) < 1).not_ge (by simpa [q] using z)
  exact extension S₀ d (mem_ball_self one_pos) e j g h A P F Q

@[expose] public def returns (c : ℂ) (κ₀ ν₀ : ι → ℕ) (i : ι) (z : ℂ) :=
  (quad c)^[ν₀ i+1] (critical (κ₀ i) c*z)/critical (κ₀ i) c

public lemma normalized (s₀ : InfiniteReturns c)
    (a₀ : Passage c κ₀ ν₀ P₀ V₁ Y G p v l K)
    (j : y ∈ ball (0:ℂ) 1) (e : z^2 = G y) :
    Tendsto (fun q : ι × ℂ ↦ returns c κ₀ ν₀ q.1 q.2) (l ×ˢ 𝓝 z) (𝓝 (v*y)) := by
  have L := forward_limit s₀ a₀ (mem_ball_zero_iff.mp j) e
    (q₀:=l ×ˢ 𝓝 z) tendsto_fst tendsto_snd
  apply ((a₀.factor.comp tendsto_fst).mul L).congr'
  apply Eventually.of_forall
  rintro ⟨i,x⟩
  have d := (a₀.marker i).nonzero
  simp only [Function.comp_apply,forward,returns]
  field_simp

public lemma agreed [l.NeBot] (s₀ : InfiniteReturns c)
    (a₀ : Passage c κ₀ ν₀ P₀ V₁ Y G p v l K)
    (g : ∀ z ∈ region G (ball 0 1), Regular l (returns c κ₀ ν₀) f z) :
    Matches f G v (ball 0 1) :=
  fun y j z w ↦ tendsto_nhds_unique (g z ⟨y,j,w.symm⟩) (normalized s₀ a₀ j w)

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
