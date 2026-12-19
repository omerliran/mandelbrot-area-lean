module

public import MandelbrotArea.RimReturnPlanePolarExclude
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
# Normalization preserves the order of every pole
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
namespace Polar
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

/-- Bound restricted to fields that have the required principal parts. -/
@[expose] public def Bound (c : ℂ) (k : ℕ) (M R : ℝ) :=
  ∀ {F : ℂ → ℂ} {X : ℝ} {w : ℂ}, Budget c 0 F X → 0 ≤ X →
    AnalyticOnNhd ℂ (zoom (critical k c) F) (patch c k R) →
    (∃ H, Controlled c k H ∧ EqOn (zoom (critical k c) F) H (patch c k R)) →
    w ∈ patch c k M → ‖zoom (critical k c) F w‖ ≤ R*X

@[expose] public def Peak (c : ℂ) (k : ℕ) (M R : ℝ) :=
  ∃ G y z, Budget c 0 G (1/R) ∧
    AnalyticOnNhd ℂ (zoom (critical k c) G) (patch c k R) ∧
    y ∈ patch c k (2*M) ∧ 1 ≤ ‖zoom (critical k c) G y‖ ∧
    (∀ w ∈ patch c k (2*M), ‖zoom (critical k c) G w‖ ≤ 1) ∧ z ∈ patch c k M ∧
    ∃ H, Controlled c k H ∧ EqOn (zoom (critical k c) G) H (patch c k R)

public lemma peak (m : 1 ≤ M) (h : 2*M ≤ R) (n : ¬Bound c k M R) : Peak c k M R := by
  unfold Bound at n
  push Not at n
  obtain ⟨F,X,w,v,p,a,⟨H,u,W⟩,q,t⟩ := n
  have e := one_pos.trans_le m
  have d := (show 0 < 2*M by positivity).trans_le h
  have Q : w ∈ patch c k (2*M) := larger e (by linarith only [e]) q
  have i : patch c k (2*M) ⊆ patch c k R := larger (by positivity) h
  obtain ⟨y,k₁,Z⟩ := (patch_compact c k (2*M)).exists_isMaxOn ⟨_,Q⟩
    (a.continuousOn.norm.mono i)
  let A := ‖zoom (critical k c) F y‖
  have r : R*X < A := t.trans_le (Z Q)
  have pos : 0 < A := lt_of_le_of_lt (by positivity) r
  let x := (1:ℂ)/(A:ℂ)
  have f : ‖x‖ = 1/A := by
    unfold x
    rw [norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg pos.le]
  have j : zoom (critical k c) (fun z ↦ x*F z) = fun z ↦ x*zoom (critical k c) F z := by
    funext z
    rw [zoom,zoom,mul_left_comm]
  have U : ‖x‖*X ≤ 1/R := by
    rw [f,div_mul_eq_mul_div,div_le_div_iff₀ pos d]
    linarith only [r]
  refine ⟨_,y,w,(Flight.Jet.multiply v x).increase U,?_⟩
  rw [j]
  refine ⟨fun z m ↦ analyticAt_const.mul (a z m),k₁,?_,?_,q,_,u.scalar x,fun z g ↦ congrArg (x*·) (W g)⟩
  · rw [norm_mul,f,div_mul_eq_mul_div,one_mul]
    exact (le_div_iff₀ pos).mpr (by rw [one_mul])
  intro z m
  rw [norm_mul,f,div_mul_eq_mul_div,one_mul,div_le_one pos]
  exact Z m

public theorem peaks (L : Ultrafilter ι) (s : InfiniteReturns c)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (m : 1 ≤ M)
    (n : ¬∃ R : ℝ, 2*M ≤ R ∧ ∀ᶠ i in (L:Filter ι), Bound c (κ₀ i) M R) :
    ∃ w : ι → ℝ, Tendsto w (L:Filter ι) atTop ∧
      ∀ᶠ i in (L:Filter ι), Peak c (κ₀ i) M (w i) := by
  let D := fun j : ℕ ↦ max (j:ℝ) (2*M)
  have p (j : ℕ) : ∀ᶠ i in (L:Filter ι), Peak c (κ₀ i) M (D j) := by
    have v : ¬∀ᶠ i in (L:Filter ι), Bound c (κ₀ i) M (D j) :=
      fun b ↦ n ⟨_,le_max_right _ _,b⟩
    exact (Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp v)).mono
      fun _ h ↦ peak m (le_max_right _ _) h
  obtain ⟨J,g,u⟩ := diagonal_choice p q (fun _ ↦ norm_pos_iff.mpr (s.no_center _))
  exact ⟨D ∘ J,tendsto_atTop_mono (fun _ ↦ le_max_left _ _) (tendsto_natCast_atTop_atTop.comp g),u⟩

end Polar

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
