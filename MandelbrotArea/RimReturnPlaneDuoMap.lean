module

public import MandelbrotArea.RimReturnPlaneDuoForced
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
# The return map centered at a strong visit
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
namespace Duo
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

namespace Revisit

/-- The return map in a coordinate centered at the first visit and scaled
by the marked post. It need not fix zero at any finite stage. -/
@[expose] public def lagMap (c : ℂ) (k i j : ℕ) (z : ℂ) : ℂ :=
  ((quad c)^[j-i] (critical i c + critical k c*z) - critical i c)/critical k c

public lemma lag_step (s : InfiniteReturns c) (x : ℂ) :
    lagMap c k i j ((x-critical i c)/critical k c) =
      ((quad c)^[j-i] x - critical i c)/critical k c := by
  rw [lagMap,mul_div_cancel₀ _ (s.no_center k),add_sub_cancel]

public lemma iterate_lag (s : InfiniteReturns c) (x : ℂ) (m : ℕ) :
    (lagMap c k i j)^[m] (((quad c)^[i] x-critical i c)/critical k c) =
      ((quad c)^[i+m*(j-i)] x-critical i c)/critical k c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply',ih,lag_step s,show i+Nat.succ m*(j-i) =
      j-i+(i+m*(j-i)) by rw [Nat.succ_mul];omega,← iterate_add_apply]

public lemma disk_entry (Ω : Source c k r R A B δ) (l : i ≤ k)
    (u : ‖Moment.point c k i‖ ≤ T) (v : 0 < ν) (w : 16*ν ≤ 1)
    (h : z ∈ ball c (ν*R)) :
    ‖((quad c)^[i] z-critical i c)/critical k c‖ ≤ 8*ν*T := by
  have p := Ω.pos
  have a := Ω.clear.pos
  have n := mem_ball.mp h
  have y : 8*dist z c < R := by
    linarith only [n,mul_le_mul_of_nonneg_right w a.le,a]
  have F := (physical_growth ((iterate_entire c i).mono (subset_univ _))
    (Ω.injective l) y).1
  rw [← critical_eq,(state _ _ _).2.deriv] at F
  change dist ((quad c)^[i] z) (critical i c) ≤ 2*dist z c*‖dyn c i‖ at F
  rw [Moment.point,norm_div,Ω.final,div_le_iff₀ p] at u
  rw [norm_div,← dist_eq_norm,Ω.final,div_le_iff₀ p]
  have S := (Ω.clear.slope l).trans (mul_le_mul_of_nonneg_left u (by norm_num))
  linarith only [F,mul_le_mul_of_nonneg_left S v.le,
    mul_le_mul_of_nonneg_right n.le (norm_nonneg (dyn c i))]

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
