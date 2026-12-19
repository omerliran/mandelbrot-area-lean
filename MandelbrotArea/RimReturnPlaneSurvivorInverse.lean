module

public import MandelbrotArea.RimReturnPlaneSurvivorCut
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
# A time-independent inverse radius at the actual destination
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


/-- Recovery of the physical inverse from the sum of the cuts. -/
public theorem Segment.of_total (s : Segment c y z k n A R) (p : 0 < R) (u : 0 < n)
    (q : ∀ B, total c y z n R n B → B ≤ 1/100) :
    ∃ G, Lift c G y n (250*R) ∧ G y = z := by
  obtain ⟨B,f,g,a,h,m,d⟩ := s.through p (le_refl n)
  have v := mul_le_mul_of_nonneg_left (q B a) p.le
  have b : ball 0 (250*R) ⊆ f '' Renorm.disk := by
    have Y := koebe_quarter h.target.ana h.target.inj
    rw [h.base] at Y
    exact (ball_subset_ball (by linarith only [d,v,p])).trans Y
  have J := DiskMap.of_bij h.target.ana h.target.inj.bijOn_image
  let H := invFunOn f Renorm.disk
  let G := fun x ↦ g (H (x-y))
  have e (x : ℂ) (l : x ∈ ball y (250*R)) : x-y ∈ f '' Renorm.disk :=
    b (mem_ball_zero_iff.mpr (by rw [← dist_eq_norm];exact mem_ball.mp l))
  refine ⟨G,⟨u,by positivity,?_,?_⟩,?_⟩
  · intro x l
    have a₀ : AnalyticAt ℂ (fun t ↦ t-y) x := analyticAt_id.sub analyticAt_const
    have b₀ : AnalyticAt ℂ H ((fun t ↦ t-y) x) := J.inverse _ (e x l)
    have d₀ : AnalyticAt ℂ g ((H ∘ (fun t ↦ t-y)) x) := h.source.ana _ (invFunOn_pos (e x l)).1
    exact d₀.comp (f:=H ∘ (fun t ↦ t-y)) (b₀.comp (f:=fun t ↦ t-y) a₀)
  · intro x l
    unfold G H
    rw [h.solves _ (invFunOn_pos (e x l)).1,(invFunOn_pos (e x l)).2,add_sub_cancel]
  · have v₀ : H (y-y) = 0 := by
      unfold H
      have k := invFunOn_pos (e _ (mem_ball_self (by positivity)))
      apply h.target.inj k.1 Charts.center_mem
      rw [k.2,sub_self,h.base]
    unfold G
    rw [v₀,m,Nat.sub_self,iterate_zero_apply]

/-- A fixed inverse radius for any duration. The separation is tested
only at differences of two critical visits before the final time. -/
public theorem Segment.inverse (s : Segment c y z k n A R) (p : 0 < R) (u : 0 < n)
    (q : separate c y z n R) :
    ∃ G, Lift c G y n (250*R) ∧ G y = z := by
  exact s.of_total p u (fun _ h ↦ h.bound q)

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
