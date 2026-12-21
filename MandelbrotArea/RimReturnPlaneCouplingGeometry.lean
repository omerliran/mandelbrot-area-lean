module

public import MandelbrotArea.RimReturnPlaneCouplingBase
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
/-!
# Positions of matched iterates with inverse derivative weights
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

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

namespace Allowance

variable {T₀ : ℕ → ℝ}

namespace Coupling

/-- Two trajectories in one univalent source disk, normalized
by the inverse derivative of the displaced one. -/
public lemma geometry (Ω : Source c k r R A B δ) (q : 1 ≤ A)
    (p : 0 < ν) (w : 6144*ν ≤ 1) (U : x ∈ ball c (ν*R))
    (L : (quad c)^[j] x = critical i c) (N : h+j ≤ k) :
    ‖critical (h+j) c‖ ≤ 2*‖critical (h+i) c‖ ∧
    ‖dyn c i/dyn c (h+i)‖*‖critical (h+i) c-critical (h+j) c‖ ≤
      4*ν*r^2*‖dyn c j‖ := by
  have y := Ω.clear.pos
  have D : (quad c)^[h+j] x = critical (h+i) c := by
    rw [iterate_add_apply,L,Visits.stage,add_comm i]
  have m : ν*R ≤ R/128 := by
    linarith only [mul_le_mul_of_nonneg_right w y.le,y]
  have z := Ω.comparable N (ball_subset_ball m U)
  rw [D] at z
  refine ⟨z.1,?_⟩
  have A₀ := shifted_ratio Ω p (by linarith only [p,w]) U L N
  have H := (norm_sub_norm_le _ _).trans A₀
  have V : ‖dyn c i / dyn c (h+i)‖ ≤ 2*‖dyn c j / dyn c (h+j)‖ := by
    linarith only [H,mul_le_mul_of_nonneg_right w (norm_nonneg (dyn c j / dyn c (h+j)))]
  have M := (physical_growth ((iterate_entire c (h+j)).mono (subset_univ (ball c R)))
    (Ω.injective N) (z:=x) (by linarith only [m,mem_ball.mp U,y])).1
  rw [D,← critical_eq,(state c c (h+j)).2.deriv,dist_eq_norm] at M
  have P : ‖critical (h+i) c-critical (h+j) c‖ ≤ 2*(ν*r^2)*‖dyn c (h+j)‖ := by
    have O := (mem_ball.mp U).le.trans (mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left y.le q).trans_eq Ω.scale) p.le)
    exact M.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left O (by norm_num))
      (norm_nonneg _))
  apply (mul_le_mul V P (norm_nonneg _) (by positivity)).trans
  rw [norm_div]
  have F := norm_pos_iff.mpr (Ω.returns.nonzero (h+j))
  field_simp
  linarith

public lemma ceiling (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (U : Shielded c k B) (J : j ≤ k) (Y : ‖critical j c‖ ≤ T*‖critical k c‖) :
    ‖dyn c (j+1)‖ ≤ 256*scaleCost*(T^2*B)^2 :=
  PhaseTube.shielded_slope s.exceptional_mem.2
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ t) b) (transfer_shield U J Y)
end Coupling
end Allowance
end Intervals
end Response
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
