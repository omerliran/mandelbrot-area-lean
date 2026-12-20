module

public import MandelbrotArea.RimReturnPlaneLagCentered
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
# Following the derivative through a fixed number of laps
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

/-- The approximating maps need not fix zero. -/
public lemma powers (p : 0 < R) (a : AnalyticAt ℂ G 0) (z : G 0 = 0)
    (h : TendstoLocallyUniformlyOn Y G l (ball 0 R))
    (f : ∀ i, Differentiable ℂ (Y i)) (m : ℕ) :
    Tendsto (fun i ↦ (Y i)^[m] 0) l (𝓝 0) ∧
    Tendsto (fun i ↦ deriv ((Y i)^[m]) 0) l (𝓝 (deriv G 0 ^ m)) := by
  induction m with
  | zero => simp; exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
  | succ m ih =>
    have j : Tendsto (fun i ↦ (Y i)^[m] 0) l (𝓝[ball 0 R] 0) := by
      rw [nhdsWithin_eq_nhds.mpr (ball_mem_nhds _ p)]
      exact ih.1
    have e := h.tendsto_comp a.continuousAt.continuousWithinAt (mem_ball_self p) j
    rw [z] at e
    refine ⟨?_,?_⟩
    · simp only [← Nat.succ_eq_add_one,iterate_succ_apply']
      exact e
    have t := (h.deriv (Eventually.of_forall fun i ↦ (f i).differentiableOn)
      isOpen_ball).tendsto_comp a.deriv.continuousAt.continuousWithinAt (mem_ball_self p) j
    rw [pow_succ']
    refine (t.mul ih.2).congr' (Eventually.of_forall ?_)
    intro i
    dsimp only
    rw [← Nat.succ_eq_add_one,iterate_succ',deriv_comp _ (f i _) ((f i).iterate m _),comp_apply]

public lemma endpoint (s : InfiniteReturns c)
    (v : Tendsto (fun i ↦ Moment.point c (κ₀ i) (ν₀ i)) l (𝓝 x))
    (p : 0 < R) (a : AnalyticAt ℂ G 0) (z : G 0 = 0)
    (h : TendstoLocallyUniformlyOn
      (fun i ↦ Revisit.lagMap c (κ₀ i) (ν₀ i) (σ₀ i)) G l (ball 0 R))
    (m : ℕ) :
    Tendsto (fun i ↦ Moment.point c (κ₀ i) (ν₀ i + m*(σ₀ i-ν₀ i))) l (𝓝 x) ∧
    Tendsto (fun i ↦ ‖deriv ((quad c)^[m*(σ₀ i-ν₀ i)]) (critical (ν₀ i) c)‖)
      l (𝓝 (‖deriv G 0‖^m)) := by
  obtain ⟨u,w⟩ := powers p a z h
    (fun i t ↦ (Revisit.lag_analytic _ _ _ _ t (mem_univ _)).differentiableAt) m
  have e := u.add v
  simp only [base s,sub_add_cancel,zero_add] at e
  simp only [slope s] at w
  rw [← norm_pow]
  exact ⟨e,w.norm⟩

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
