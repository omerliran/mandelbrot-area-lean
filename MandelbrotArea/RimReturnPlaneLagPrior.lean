module

public import MandelbrotArea.RimReturnPlaneLagEarly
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
# Nonresonant collisions bound the entire earlier local visit count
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

open Gap.Rotor Gap.RigidReturn.Extension
variable {ζ₁ κ₁ : ℝ} {q : ℕ} {𝒜 : ℕ → ℝ}

variable {C₁ : ι → ℂ} {a₁ D₁ : ι → ℝ} {L₀' : Ultrafilter ι}

open Sweep.NearlyNeutral
variable {l₀ b₁ l₁ : ℕ}

public lemma exit_ratio (s : InfiniteReturns c) (l : i ≤ j) :
    mulAt c (critical (i+1) c) (j-i) = dyn c (j+1)/dyn c (i+1) := by
  have H := Visits.chain_rule (c:=c) (Nat.succ_le_succ l)
  rw [Nat.succ_sub_succ_eq_sub] at H
  rw [H,mul_div_cancel_right₀ _ (s.nonzero _)]

public lemma exit_size (s : InfiniteReturns c) (p : 0 < α)
    (v : ‖Moment.point c k i‖ ≤ T) :
    dist (critical (i+1) c) c ≤ (T/α)^2*(α*‖critical k c‖)^2 := by
  rw [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center _))] at v
  rw [square_distance,← mul_pow,← mul_assoc,div_mul_cancel₀ _ p.ne']
  exact pow_le_pow_left₀ (norm_nonneg _) v 2

/-- A uniform count on the original scale through the first visit.
The prescribed multiplier is in the coordinate after squaring. -/
public theorem prior (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (v : a ≠ 0)
    (f : ∀ n : ℕ, 0 < n → a^n ≠ 1) :
    ∃ δ : ℝ, ∃ N : ℕ, 0 < δ ∧
      ∀ {c : ℂ} {k i j : ℕ}, InfiniteReturns c → Shielded c k B →
      Revisit c k i j T η δ → dist (dyn c (j+1)/dyn c (i+1)) a ≤ δ →
      (Moment.visits c k i (Moment.point c k i) δ).card ≤ N := by
  obtain ⟨α,p,h,H⟩ := Extension.base b
  have y : 1 ≤ (T/α)^2 := one_le_pow₀ ((one_le_div p).mpr (h.trans t))
  obtain ⟨d,q,U⟩ := early_floor y e v f 1
  have u := one_pos.trans_le t
  let δ := min d (min 1 (d*α^2/(2*T+1)))
  have r : 0 < δ := by unfold δ; positivity
  have z : δ ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have w : δ*(2*T+1) ≤ d*α^2 := (le_div_iff₀ (by positivity)).mp
    ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨N,K⟩ := Sweep.count b (show 1 ≤ T+1 by linarith) q
  refine ⟨δ,N,r,?_⟩
  intro c k i j s A W Q
  have B₀ := H s.exceptional_mem.2 A
  have J := W.first
  have F := W.last
  have V (n : ℕ) (C : dist (Moment.point c k n) (Moment.point c k i) ≤ δ) :
      dist (critical (n+1) c) (critical (i+1) c) ≤ d*(α*‖critical k c‖)^2 := by
    rw [mul_pow,← mul_assoc]
    exact (square_close s z W.bounded (mem_visits.mpr ⟨le_refl n,C⟩)).trans
      (mul_le_mul_of_nonneg_right w (sq_nonneg _))
  refine K s A ?_
  intro n g
  obtain ⟨l,m⟩ := mem_visits.mp g
  have R := post_size g W.bounded z
  rw [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center _))] at R
  refine ⟨by omega,R,?_⟩
  have E : i+1+(j-i) = j+1 := by omega
  apply U B₀ s (Nat.succ_pos i) (by omega) (Nat.sub_pos_of_lt J) (by omega)
    (exit_size s p W.bounded) (by rw [E]; exact exit_size s p W.next)
    W.strong (by rw [E]; exact V _ W.gap) (by
      rw [exit_ratio s J.le]; exact Q.trans (min_le_left ..))
    (Nat.succ_pos n) (by omega) (by omega) (V _ m)

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
