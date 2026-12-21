module

public import MandelbrotArea.RimReturnPlaneFlatPair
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
# A uniform bound indexed by the first two visits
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

/-- The constant is uniform over all isolated pairs of sufficiently
small relative separation at the given parameter. -/
public theorem uniform (s : InfiniteReturns c) (h : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < σ) :
    ∃ P δ : ℝ, 0 < P ∧ 0 < δ ∧ ∀ ⦃k i j : ℕ⦄, Shielded c k B →
      Duo.Pair c k i j T σ δ → velocity c i ≠ velocity c j ∧
        Bounds c k (P*‖velocity c i - velocity c j‖) := by
  by_contra H
  let a (n : ℕ) := (1:ℝ)/(n+1:ℝ)
  have bad (n : ℕ) : ∃ k i j : ℕ, Shielded c k B ∧ Duo.Pair c k i j T σ (a n) ∧
      ¬(velocity c i ≠ velocity c j ∧ Bounds c k (((n:ℝ)+1)*‖velocity c i - velocity c j‖)) := by
    by_contra! Z
    exact H ⟨_,_,by positivity,show 0 < a n by unfold a; positivity,
      fun {_ _ _} x y ↦ Z _ _ _ x y⟩
  choose k i j S Q W using bad
  let L := Ultrafilter.of (atTop:Filter ℕ)
  have q : Tendsto a (L:Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  obtain ⟨⟨P,_,U⟩,_⟩ := isolated_limit (κ₀:=k) (I₀:=i) (J₁:=j) L s h b t p
    (fun _ y ↦ (q.eventually (ge_mem_nhds y)).mono fun n f ↦ ⟨S n,(Q n).relax f⟩)
  have R : Tendsto (fun n : ℕ ↦ (n:ℝ)) (L:Filter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _)
  obtain ⟨n,⟨d,f⟩,a₁⟩ := (U.and (R.eventually (eventually_ge_atTop P))).exists
  exact W n ⟨d,f.mono (mul_le_mul_of_nonneg_right (by linarith only [a₁]) (norm_nonneg _))⟩

/-- The scale is the distance to the nearest center through period
k+1. The common factor applies simultaneously to all visits. -/
@[expose] public def Small (c : ℂ) (k : ℕ) (ε : ℝ) :=
  ∃ P : ℝ, 0 < P ∧ proximity c k * P ≤ ε ∧ Bounds c k P

public theorem isolated_small (s : InfiniteReturns c) (h : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < σ) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃k i j : ℕ⦄, Shielded c k B →
      Duo.Pair c k i j T σ δ → Small c k ε := by
  by_contra! H
  let a (n : ℕ) := (1:ℝ)/(n+1:ℝ)
  choose k i j S Q W using fun n ↦ H (a n) (by unfold a; positivity)
  let L := Ultrafilter.of (atTop:Filter ℕ)
  have q : Tendsto a (L:Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  obtain ⟨⟨P,z,U⟩,V⟩ := isolated_limit (κ₀:=k) (I₀:=i) (J₁:=j) L s h b t p
    (fun _ y ↦ (q.eventually (ge_mem_nhds y)).mono fun n f ↦ ⟨S n,(Q n).relax f⟩)
  have F := V.const_mul P
  rw [mul_zero] at F
  obtain ⟨n,⟨d,f⟩,a₁⟩ := (U.and (F.eventually (ge_mem_nhds e))).exists
  exact W n ⟨_,mul_pos z (norm_sub_pos_iff.mpr d),by rwa [mul_left_comm],f⟩

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
