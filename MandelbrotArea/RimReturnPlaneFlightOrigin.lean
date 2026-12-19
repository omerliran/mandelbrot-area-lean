module

public import MandelbrotArea.RimReturnPlaneFlightCoincide
public import MandelbrotArea.RimReturnGapPowerArcHull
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
# A near-identity iterate cannot surround the critical point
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
open Rescaling.Span
variable {α₀ β₀ γ₀ : ℝ}

public lemma null_deriv (c : ℂ) (p : 0 < n) : deriv ((quad c)^[n]) 0 = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [iterate_succ,deriv_comp 0 ((iterate_entire c _ _ (mem_univ _)).differentiableAt)
    (quad_deriv c 0).differentiableAt,(quad_deriv c 0).deriv,mul_zero,mul_zero]

public lemma no_solid (p : 0 < R) (q : 0 < n)
    (A : ∀ z ∈ S, ∀ w ∈ closedBall z R, dist ((quad c)^[n] w) w ≤ R/4) :
    (0:ℂ) ∉ solid S := by
  intro H
  let F := (quad c)^[n] - id
  have e : AnalyticOnNhd ℂ F univ := (iterate_entire c n).sub analyticOnNhd_id
  have G : Differentiable ℂ F := fun w ↦ (e _ (mem_univ w)).differentiableAt
  have B (w) (g : w ∈ closedBall (0:ℂ) R) : ‖F w‖ ≤ R/4 := by
    apply Circuit.translated H g G (by positivity)
    intro z t y b
    exact (dist_eq_norm _ _).symm.trans_le (A z t y b)
  have J := Sweep.Branches.Power.Arc.slope e p B
  have d : deriv F 0 = 0 - 1 := by
    exact (((iterate_entire c n 0 (mem_univ _)).differentiableAt.hasDerivAt.sub
      (hasDerivAt_id (0:ℂ))).deriv).trans (by rw [null_deriv _ q])
  rw [d,zero_sub,norm_neg,norm_one] at J
  linarith only [p,J]

public theorem hull (T : ℝ) (a : 0 < α₀) (b : 1024*α₀ ≤ 1) (v : 4*α₀ ≤ β₀) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c x : ℂ} {n : ℕ} {L : ℝ} {U : Set ℂ},
      0 < L → 0 < n → Extension.Disk c x n L β₀ θ →
      IsPreconnected U → x ∈ U → U ⊆ closedBall x (T*L^2) →
      (∀ y ∈ U, β₀/2*L^2 ≤ dist y x → Sweep.Branches.Power.Arc.Clear c y n L α₀) →
      (0:ℂ) ∉ solid U := by
  obtain ⟨m,D⟩ := Circuit.reach (T/α₀)
  obtain ⟨θ,p,_,W⟩ := Sweep.Branches.Power.Arc.around a b v m (show 0 < α₀/4 by positivity)
  refine ⟨θ,p,?_⟩
  intro c x n L U h o e u j r F
  apply no_solid (c:=c) (mul_pos a (sq_pos_of_pos h)) o
  intro z g w G
  have P := D u j g (show 0 < α₀*L^2 by positivity) (by
    intro y i
    rw [mem_closedBall,← mul_assoc,div_mul_cancel₀ _ a.ne']
    exact mem_closedBall.mp (r i))
  exact (W h F P e w G).trans_eq (by ring)

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
