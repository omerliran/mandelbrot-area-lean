module

public import MandelbrotArea.RimReturnPlaneSurvivorAvoid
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
# Surviving paths at every resolution and with arbitrary visit count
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
namespace Survivor
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}


open Duo Delivery
variable {σ₀ : ι → ℕ}

/-- Survival at every radius, avoiding each compact target in W,
the finite tube, and a fixed multiple of the critical scale. -/
@[expose] public def remains (l : Filter ι) (c : ℂ) (κ₀ σ₀ : ι → ℕ) (α : ℝ) (W : Set ℂ) :=
  {o | ∀ S ⊆ W, IsCompact S → ∀ r : ℝ, 0 < r → ∀ n : ℕ,
    ∀ᶠ v in l, passes c (κ₀ v) (σ₀ v) α S o r n}

public lemma remains.mono (j : S ⊆ W) :
    remains l c κ₀ σ₀ α W ⊆ remains l c κ₀ σ₀ α S :=
  fun _ h K a ↦ h K (a.trans j)

public theorem paths (L : Ultrafilter ι) (s : InfiniteReturns c)
    (p : 0 < α) (a : IsCompact S) (d : S ⊆ W)
    (g : ∀ᶠ v in (L:Filter ι), gate c (κ₀ v) (σ₀ v) α S)
    (j : o ∉ limitTube (L:Filter ι) c κ₀ σ₀ α)
    (v : o ∈ lives (L:Filter ι) c κ₀ W) :
    o ∈ remains (L:Filter ι) c κ₀ σ₀ α W := by
  obtain ⟨R,q,F⟩ := outside L s j
  intro U b k r h n
  have e := v _ (union_subset d b) (a.union k) _ (lt_min h q) (n+1)
  filter_upwards [F,g,e] with i x y z
  obtain ⟨w,t,m,l,H,J⟩ := y.recurrent p (fun _ u ↦ x _ (closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)) u)) z
  exact ⟨w,t,m,l,fun a b ↦ closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)) (H a b),J⟩

public structure PathBarrier (l : Filter ι) (c : ℂ) (κ₀ σ₀ : ι → ℕ) (α : ℝ) (S W : Set ℂ) : Prop
    extends Barrier l c κ₀ S W where
  target : ∃ K ⊆ W, IsCompact K ∧ ∀ᶠ v in l, gate c (κ₀ v) (σ₀ v) α K
  regular : limitTube l c κ₀ σ₀ α ∩ Reach.clear l c κ₀ ⊆ W
  paths : Reach.clear l c κ₀ \ W ⊆ remains l c κ₀ σ₀ α W

public theorem PathBarrier.weaken (f : PathBarrier l c κ₀ σ₀ α S W) (j : O ⊆ S) :
    PathBarrier l c κ₀ σ₀ α O W := ⟨f.toBarrier.weaken j,f.target,f.regular,f.paths⟩

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
