module

public import MandelbrotArea.RimReturnPlaneOrderedSpend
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
# A derivative bound for a sequence of omitted values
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

/-- The chart at the earlier index need only miss the base points
of charts with larger indices. -/
public structure Sequence (c : ℂ) (U : Set ℂ) (I : Finset ℕ)
    (G : ℕ → ℂ → ℂ) (V : ℕ → ℂ) : Prop where
  ana : ∀ i ∈ I, AnalyticOnNhd ℂ (G i) Renorm.disk
  into : ∀ i ∈ I, MapsTo (G i) Renorm.disk U
  inside : ∀ i ∈ I, ‖V i‖ < 1
  common : ∀ i ∈ I, G i (V i) = c
  misses : ∀ i ∈ I, ∀ j ∈ I, i < j → G j 0 ∉ G i '' Renorm.disk

@[expose] public def remaining (U : Set ℂ) (I : Finset ℕ) (G : ℕ → ℂ → ℂ) :=
  {z ∈ U | ∀ i ∈ I, z ≠ G i 0}

public lemma Sequence.restrict_indices (h : Sequence c U J₀ G₂ V₂)
    {I : Finset ℕ} (l : I ⊆ J₀) : Sequence c U I G₂ V₂ :=
  ⟨fun i a ↦ h.ana i (l a),fun i a ↦ h.into i (l a),
    fun i a ↦ h.inside i (l a),fun i a ↦ h.common i (l a),
    fun i a j b ↦ h.misses i (l a) j (l b)⟩

public lemma telescope {a b c x y : ℝ}
    (v : 0 ≤ y) (w : c ≤ b*(1-y/32))
    (m : b*(1+x/32) ≤ a) (t : 0 ≤ b) (p : 0 ≤ x) :
    c*(1+(y+x)/32) ≤ a := by
  have l : c ≤ b := w.trans (mul_le_of_le_one_right t (by linarith))
  linarith only [m,w,l,mul_le_mul_of_nonneg_right l v,mul_le_mul_of_nonneg_right l p]

public theorem Sequence.delete (h : Sequence c U J₀ G₂ V₂)
    (u : Univalent.Punctured.Projection c U F) :
    ∃ H : ℂ → ℂ, Univalent.Punctured.Projection c (remaining U J₀ G₂) H ∧
      ‖deriv H 0‖*(1+(∑ i ∈ J₀, Univalent.Punctured.loss (V₂ i))/32) ≤ ‖deriv F 0‖ := by
  induction J₀ using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with rfl|l
    · exact ⟨F,restrict u (fun _ m ↦ m.1),by simp⟩
    let i := J.min' l
    have b : i ∈ J := J.min'_mem l
    have r := Finset.erase_subset i J
    obtain ⟨g,P,Q⟩ := ih (J.erase i) (Finset.erase_ssubset b) (h.restrict_indices r)
    have d : MapsTo (G₂ i) Renorm.disk (remaining U (J.erase i) G₂) := by
      intro z a
      refine ⟨h.into i b a,?_⟩
      intro j e H
      have f := Finset.mem_erase.mp e
      exact h.misses i b j f.2 ((J.min'_le _ f.2).lt_of_ne f.1.symm) ⟨z,a,H⟩
    have k : remaining U J G₂ ⊆ remaining U (J.erase i) G₂ :=
      fun _ m ↦ ⟨m.1,fun _ v ↦ m.2 _ (r v)⟩
    obtain ⟨H,t,p⟩ := spend P (h.ana i b) d (h.common i b) (h.inside i b) k
      (fun m ↦ m.2 i b rfl)
    refine ⟨H,t,?_⟩
    rw [← Finset.add_sum_erase _ _ b]
    exact telescope (sq_nonneg _) p Q (norm_nonneg _)
      (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
