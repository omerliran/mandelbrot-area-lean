module

public import MandelbrotArea.RimReturnPlaneReachWall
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
# Diagonal normalized witnesses for a failed window estimate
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
namespace Reach

/-- Local estimate at one window size. -/
@[expose] public def Estimate (c : ℂ) (k : ℕ) (M R : ℝ) :=
  ∀ {F : ℂ → ℂ} {X : ℝ} {w : ℂ}, Budget c 0 F X → 0 ≤ X →
    AnalyticOnNhd ℂ (zoom (critical k c) F) (patch c k R) →
    w ∈ patch c k M → ‖zoom (critical k c) F w‖ ≤ R*X

@[expose] public def Witness (c : ℂ) (k : ℕ) (M R : ℝ) :=
  ∃ G y z, Budget c 0 G (1/R) ∧
    AnalyticOnNhd ℂ (zoom (critical k c) G) (patch c k R) ∧
    y ∈ patch c k (2*M) ∧ 1 ≤ ‖zoom (critical k c) G y‖ ∧
    (∀ w ∈ patch c k (2*M), ‖zoom (critical k c) G w‖ ≤ 1) ∧ z ∈ patch c k M

public lemma witness (m : 1 ≤ M) (d : 2*M ≤ R) (h : ¬Estimate c k M R) : Witness c k M R := by
  unfold Estimate at h
  push Not at h
  obtain ⟨F,X,w,b,p,a,i,t⟩ := h
  obtain ⟨G,y,B₀,A₀,Y₁,Y₂,H⟩ := normalize m d b p a i t
  exact ⟨G,y,w,B₀,A₀,Y₁,Y₂,H,i⟩

public theorem diagonal (L : Ultrafilter ι) (s : InfiniteReturns c)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (m : 1 ≤ M)
    (n : ¬∃ R : ℝ, 2*M ≤ R ∧ ∀ᶠ i in (L:Filter ι), Estimate c (κ₀ i) M R) :
    ∃ w : ι → ℝ, Tendsto w (L:Filter ι) atTop ∧
      ∀ᶠ i in (L:Filter ι), Witness c (κ₀ i) M (w i) := by
  let D := fun j : ℕ ↦ max (j:ℝ) (2*M)
  have p (j : ℕ) : ∀ᶠ i in (L:Filter ι), Witness c (κ₀ i) M (D j) := by
    have v : ¬∀ᶠ i in (L:Filter ι), Estimate c (κ₀ i) M (D j) :=
      fun b ↦ n ⟨_,le_max_right _ _,b⟩
    exact (Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp v)).mono
      fun _ h ↦ witness m (le_max_right _ _) h
  obtain ⟨J,g,u⟩ := diagonal_choice p q (fun _ ↦ norm_pos_iff.mpr (s.no_center _))
  exact ⟨D ∘ J,tendsto_atTop_mono (fun _ ↦ le_max_left _ _) (tendsto_natCast_atTop_atTop.comp g),u⟩

public lemma retract [l.NeBot] {p : ι → Prop} (a : ∀ᶠ i in l, p i) :
    ∃ j : ι → ι, j =ᶠ[l] id ∧ ∀ i, p (j i) := by
  obtain ⟨i,b⟩ := a.exists
  refine ⟨fun x ↦ if p x then x else i,a.mono fun _ h ↦ ite_eq_left h,fun x ↦ ?_⟩
  dsimp only
  split
  · assumption
  exact b

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
