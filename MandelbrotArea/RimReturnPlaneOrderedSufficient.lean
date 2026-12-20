module

public import MandelbrotArea.RimReturnPlaneOrderedColor
public import MandelbrotArea.RimReturnPlaneSurvivorSparse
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
# A finite past-only inverse test at a shielded return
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
public lemma threshold (h : After c k A i) (u : C ≤ A) : After c k C i := by
  obtain ⟨j,l,t,z,r,w⟩ := h
  exact ⟨j,l,t,z,r,(mul_le_mul_of_nonneg_right u dist_nonneg).trans_lt w⟩

public theorem sufficient (b : 1 ≤ B) (a : 0 < α) (N : ℕ) :
    ∃ A : ℝ, B ≤ A ∧ ∀ {c z o : ℂ} {k n : ℕ} {r : ℝ},
      InfiniteReturns c → Shielded c k B →
      0 < r → 1025*r ≤ ‖o‖ → 0 < n →
      (∀ i : ℕ, dist (Moment.point c k i) o ≤ 1025*r → After c k A i) →
      let u := critical k c
      let y := (quad c)^[n] z
      y ∈ closedBall (u*o) (‖u‖*r) →
      (∀ i < n, α*‖u‖ ≤ ‖(quad c)^[i] z‖) →
      sparse (past c y z n (‖u‖*r)) (times c y n (‖u‖*r)) N →
      ∃ G, Lift c G y n (250*(‖u‖*r)) ∧ G y = z := by
  obtain ⟨A,_,H⟩ := color b a N
  let D := max B (max A (10^103/α^2))
  refine ⟨D,le_max_left ..,?_⟩
  intro c z o k n r s h p q n₀ f u y m l w
  have t : 10^103/α^2 ≤ D := (le_max_right ..).trans (le_max_right ..)
  have E := Survivor.setup s a (le_refl (10^103:ℝ)) q (le_refl _)
    (fun j v ↦ threshold (f j v) t) rfl m l
  have P := mul_pos (norm_pos_iff.mpr (s.no_center k)) p
  apply E.of_total P n₀
  intro M z₀
  apply H s h P E.size l _ z₀ w
  intro i q₀
  apply threshold _ (show A ≤ D from (le_max_left ..).trans (le_max_right ..))
  apply f
  have V := norm_pos_iff.mpr (s.no_center k)
  rw [Moment.point,Plane.shifted (s.no_center _),div_le_iff₀ V]
  change critical i c ∈ ball y (1024*(‖u‖*r)) at q₀
  change dist (critical i c) (u*o) ≤ 1025*r*‖u‖
  linarith only [mem_ball.mp q₀,mem_closedBall.mp m,dist_triangle (critical i c) y (u*o)]

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
