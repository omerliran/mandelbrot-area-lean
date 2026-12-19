module

public import MandelbrotArea.RimReturnPlanePunctureExhaustion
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
# A finite estimate allowing arbitrary earlier poles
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
public theorem finite (s : InfiniteReturns c) (b : 1 ≤ B) (k₀ : 1 ≤ K) (Λ : ℝ → ℝ)
    (m : 1 ≤ M) :
    ∃ R : ℝ, M ≤ R ∧ ∀ {k n : ℕ} {F H G : ℂ → ℂ} {w p v : ℂ},
    Shielded c k B → Marker c k n G p v K → Budget c 0 F (1/R) →
    AnalyticOnNhd ℂ H (window c k n R) → growth c k n H Λ R 1 →
    w ∈ window c k n M → 1 ≤ ‖H w‖ →
    ∃ z, TestedOn c k R z ∧ 1/R < ‖zoom (critical k c) F z - H z‖ := by
  let L := Ultrafilter.of (atTop:Filter ℝ)
  by_contra! V
  let D := fun x : ℝ ↦ max x M
  have d : Tendsto D (L:Filter ℝ) atTop :=
    (tendsto_atTop_mono (f:=id) (fun x ↦ le_max_left x M) tendsto_id).mono_left
      (Ultrafilter.of_le _)
  choose k n F Y G w p v t J Z a g i l q using fun x ↦ V (D x) (le_max_right _ _)
  have T : Tested c k (L:Filter ℝ) F B :=
    ⟨t,fun x ↦ 1/D x,tendsto_const_nhds.div_atTop d,Z⟩
  obtain ⟨H,A,C⟩ := exhaustion L a g d
  obtain ⟨y,e⟩ := Univalent.cluster L w (fun x ↦ (i x).1)
  have N := window_limit (one_pos.trans_le m) e i
  have P : 1 ≤ ‖H y‖ := ge_of_tendsto ((C y N).comp tendsto_id e).norm
    (Eventually.of_forall l)
  have W : EqOn H 0 (domain (L:Filter ℝ) c k n) := by
    apply zero L s b k₀ T J A
    intro x j p
    exact sampled p j d (C x (domain_mem (fun z ↦ (J z).time) j (norm_pos_iff.mp p))) q
  exact (zero_lt_one : (0:ℝ) < 1).not_ge (by simpa [show H y = 0 from W N] using P)

/-- A bound independent of time and of all the pole orders and residues.
The observation point only needs to stay away from zero and the
earlier posts. The error is measured on the smaller test set. -/
public theorem estimate (s : InfiniteReturns c) (b : 1 ≤ B) (k₀ : 1 ≤ K)
    (Λ : ℝ → ℝ) (m₁ : 1 ≤ M) :
    ∃ R : ℝ, M ≤ R ∧ ∀ {k n : ℕ} {F H G : ℂ → ℂ} {w p v : ℂ} {X Y A : ℝ},
    Shielded c k B → Marker c k n G p v K → Budget c 0 F X → 0 ≤ X → 0 ≤ Y →
    AnalyticOnNhd ℂ H (window c k n R) → growth c k n H Λ R A →
    w ∈ window c k n M → A ≤ ‖H w‖ →
    (∀ z, TestedOn c k R z → ‖zoom (critical k c) F z - H z‖ ≤ Y) →
    A ≤ R*(X+Y) := by
  obtain ⟨R,l,E⟩ := finite s b k₀ Λ m₁
  refine ⟨R,l,?_⟩
  intro k n F H W w p u X Y A t W₀ D a m j G q₀ P L
  by_contra! g
  let v := (1:ℂ)/(A:ℂ)
  have q := one_pos.trans_le (m₁.trans l)
  have y : 0 < A := lt_of_le_of_lt (by positivity) g
  have V : ‖v‖ = 1/A := by
    rw [show v = (1:ℂ)/(A:ℂ) by rfl,norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg y.le]
  have i : ‖v‖*X ≤ 1/R := by
    rw [V,div_mul_eq_mul_div,div_le_div_iff₀ y q]
    linarith only [g,mul_nonneg q.le m]
  have U : growth c k n (fun z ↦ v*H z) Λ R 1 := by
    intro u t₁ t₂ x e
    rw [norm_mul,V,div_mul_eq_mul_div,one_mul,mul_one,div_le_iff₀ y]
    exact G _ t₁ t₂ _ e
  have Q : 1 ≤ ‖v*H w‖ := by
    rw [norm_mul,V,div_mul_eq_mul_div,one_mul,one_le_div y]
    exact P
  obtain ⟨z,t₀,Z⟩ := E (H:=fun x ↦ v*H x) t W₀ ((Flight.Jet.multiply D v).increase i)
    (fun z m ↦ analyticAt_const.mul (j z m)) U q₀ Q
  rw [zoom,mul_left_comm,← mul_sub,norm_mul,V,div_mul_eq_mul_div,div_lt_div_iff₀ q y] at Z
  have w₀ := L z t₀
  unfold zoom at w₀
  linarith only [Z,g,mul_nonneg q.le a,mul_le_mul_of_nonneg_left w₀ q.le]

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
