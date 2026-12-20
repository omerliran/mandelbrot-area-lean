module

public import MandelbrotArea.RimReturnPlaneLagStrict
public import MandelbrotArea.RimReturnPlaneReachDerivative
public import MandelbrotArea.RimReturnPlaneDuoTimed
public import MandelbrotArea.RimReturnPlaneOrderedPrefix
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
# Uniform expansion with a bound on visits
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
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

/-- Uniform expansion for any sufficiently close strong pair with a
bounded count on a disk about the first visit. -/
public theorem bounded_expansion (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) (p : 0 < R) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃k i j : ℕ⦄, Shielded c k B → Revisit c k i j T η δ →
      (Moment.visits c k k (Moment.point c k i) R).card ≤ N →
      (1+δ)*‖dyn c i‖ ≤ ‖dyn c j‖ := by
  by_contra! U
  let a := fun n : ℕ ↦ (1:ℝ)/(n+1:ℝ)
  let L := Ultrafilter.of (atTop:Filter ℕ)
  have q : Tendsto a (L:Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  choose k i j h r V W using fun n ↦ U (a n) (by unfold a; positivity)
  obtain ⟨x,v⟩ := Univalent.cluster L (fun n ↦ Moment.point c (k n) (i n))
    (fun n ↦ (r n).bounded)
  have H (ε : ℝ) (y : 0 < ε) : ∀ᶠ n in (L:Filter ℕ), Shielded c (k n) B ∧
      Revisit c (k n) (i n) (j n) T η ε :=
    (q.eventually (ge_mem_nhds y)).mono fun n w ↦ ⟨h n,(r n).relax w⟩
  have F : Focused (L:Filter ℕ) c k B T η
      (fun k i ↦ (Moment.visits c k k (Moment.point c k i) R).card ≤ N) x := by
    intro ε y
    filter_upwards [H ε y,v.eventually (closedBall_mem_nhds x y)] with n Z M
    exact ⟨Z.1,i n,j n,Z.2,V n,mem_closedBall.mp M⟩
  obtain ⟨ρ,u,J⟩ := Duo.isolated L (F.nonzero s b) (half_pos p) (Duo.local_bound p F)
  obtain ⟨μ,m,G⟩ := strict L s b t e H v ⟨F.missing,ρ,u,
    fun _ l d ↦ J _ (dist_pos.mpr d) (mem_closedBall.mp l)⟩
  have Q := q.const_add 1
  rw [add_zero] at Q
  refine m.not_ge (le_of_tendsto_of_tendsto G.norm Q (Eventually.of_forall fun n ↦ ?_))
  dsimp only
  rw [Reach.lag_deriv s (r n).first.le,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.nonzero _))]
  exact (W n).le

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
