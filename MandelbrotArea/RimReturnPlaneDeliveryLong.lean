module

public import MandelbrotArea.RimReturnPlaneDeliveryDepart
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
# Control past every fixed multiple of the marked time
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
namespace Delivery
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

open Duo
variable {u₀ : ℕ} {σ₀ : ι → ℕ}

@[expose] public def long (l : Filter ι) (κ₀ τ₁ : ι → ℕ) :=
  ∀ N : ℕ, ∀ᶠ v in l, N*(κ₀ v+1) ≤ τ₁ v

@[expose] public def segment (l : Filter ι) (c : ℂ) (κ₀ τ₁ : ι → ℕ) : Set ℂ :=
  {y | ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l,
    ∃ n ≤ τ₁ v, dist (Moment.point c (κ₀ v) n) y ≤ ε}

public lemma segment_subset : segment l c κ₀ τ₁ ⊆ postLimit l c κ₀ := by
  intro x h ε a
  filter_upwards [h ε a] with v H
  obtain ⟨n,_,d⟩ := H
  exact ⟨n,d⟩

/-- The time margin converts divergence in the number of lags into
divergence as a multiple of the entire prefix length. -/
public theorem extend (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (a : 0 < α) (u : 0 < ρ)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l, Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (ν₀ v) (σ₀ v) T η ε ∧
      κ₀ v+1 ≤ (u₀+1)*(κ₀ v+1-ν₀ v)) :
    ∃ d : ℝ, ∃ τ₁ : ι → ℕ, 0 < d ∧ long l κ₀ τ₁ ∧
      (∀ᶠ v in l,
        d < dist (Moment.point c (κ₀ v) (τ₁ v)) (Moment.point c (κ₀ v) (ν₀ v)) ∧
        dist (Moment.point c (κ₀ v) (τ₁ v)) (Moment.point c (κ₀ v) (ν₀ v)) ≤ ρ ∧
        ∀ n ≤ τ₁ v, Moment.point c (κ₀ v) n ∈ tube c (κ₀ v) (σ₀ v) α) ∧
      segment l c κ₀ τ₁ ⊆ limitTube l c κ₀ σ₀ α := by
  obtain ⟨d,z,F⟩ := depart b t e a u
  obtain ⟨r,P,q,H⟩ := Revisit.fixed_spacing b t e
  let m := fun v ↦ firstOut c (κ₀ v) (ν₀ v) (σ₀ v) d
  let τ₁ := fun v ↦ ν₀ v + m v*(σ₀ v-ν₀ v)
  have G : long l κ₀ τ₁ := by
    intro N
    obtain ⟨ε,y,J⟩ := F (N*((u₀+1)*P))
    filter_upwards [w _ (lt_min y q)] with v V
    obtain ⟨h,j,g⟩ := V
    have K := H s h j (lt_min y q) (min_le_right _ _)
    have L : N*((u₀+1)*P) < m v := (J s h (j.relax (min_le_left _ _))).1
    calc
      _ ≤ N*((u₀+1)*(P*(σ₀ v-ν₀ v))) :=
        Nat.mul_le_mul_left N (g.trans (Nat.mul_le_mul_left _ (by omega)))
      _ = N*((u₀+1)*P)*(σ₀ v-ν₀ v) := by rw [Nat.mul_assoc,Nat.mul_assoc]
      _ ≤ m v*(σ₀ v-ν₀ v) := Nat.mul_le_mul_right _ L.le
      _ ≤ τ₁ v := Nat.le_add_left _ _
  obtain ⟨ε,i,J⟩ := F 0
  have E := (w ε i).mono fun _ f ↦ (J s f.1 f.2.1).2
  refine ⟨d,τ₁,z,G,E,?_⟩
  intro x j δ p
  filter_upwards [j δ p,E] with v v₁ v₂
  obtain ⟨n,l,h⟩ := v₁
  exact ⟨_,v₂.2.2 n l,h⟩

end Delivery

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
