module

public import MandelbrotArea.RimReturnPlanePolarObstruction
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
# Bounds on any fixed patch with tests at nonisolated points and infinity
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

/-- Uniform estimates on any fixed window. Bounded pole multiplicity has
removed every local test at an isolated point of the excluded prefix. -/
public theorem estimate (L : Ultrafilter ι) (s : InfiniteReturns c)
    (h : ¬Ample c) (b : 1 ≤ B)
    (v : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B)
    (q : Tendsto (fun i ↦ ‖critical (κ₀ i) c‖) (L:Filter ι) (𝓝 0))
    (g : Accumulation (postLimit (L:Filter ι) c κ₀) (Reach.clear (L:Filter ι) c κ₀))
    (m : 1 ≤ M) :
    ∃ R : ℝ, 2*M ≤ R ∧ ∀ᶠ i in (L:Filter ι), Bound c (κ₀ i) M R := by
  obtain ⟨S,u,k,w⟩ := no_protected s b v g
  obtain ⟨P,p,V⟩ := compact_window k u
  let A := max P M
  have W : ∃ R : ℝ, 2*A ≤ R ∧ ∀ᶠ i in (L:Filter ι), Bound c (κ₀ i) A R :=
    Classical.byContradiction fun n ↦ w (obstruct L s h b v q (p.trans (le_max_left P M))
      (V.mono fun _ t ↦ t.trans (larger (one_pos.trans_le p) (le_max_left _ _))) n)
  obtain ⟨R,d,j⟩ := W
  have a : M ≤ A := le_max_right _ _
  refine ⟨R,by linarith only [a,d],?_⟩
  filter_upwards [j] with i e
  intro F X z t y H f l
  exact e t y H f (larger (one_pos.trans_le m) a l)

public lemma Bound.eq (m : 1 ≤ M) (d : 2*M ≤ R) (e : Bound c k M R)
    (t : Budget c 0 F X) (p : 0 ≤ X) (r : Controlled c k H)
    (a : AnalyticOnNhd ℂ H (patch c k (2*R)))
    (g : ∀ z, TestedOn c k (2*R) z → zoom (critical k c) F z = H z)
    (j : TestedOn c k M w) : ‖H w‖ ≤ R*X := by
  have l : 1 ≤ R := by linarith only [m,d]
  have u : R ≤ 2*R := by linarith only [l]
  have f : EqOn (zoom (critical k c) F) H (patch c k R) := fun z i ↦
    g z (window_iff.mp (larger (one_pos.trans_le l) u i))
  have h := window_iff.mpr j
  rw [← f (larger (one_pos.trans_le m) (by linarith only [d,m] : M ≤ R) h)]
  exact e t p (analytic_zoom l a g) ⟨H,r,f⟩ h

end Polar

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
