module

public import MandelbrotArea.RimReturnPlaneDuoLonger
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
# A univalent disk beyond each interior collision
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

public theorem trial_clear (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (u₀ : ℕ) :
    ∃ L : ℝ, 1 < L ∧ ∀ {c : ℂ} {k m : ℕ} {ε R : ℝ},
      InfiniteReturns c → InteriorTrial c B T R η u₀ ε k →
      0 < ε → L^(m+1)*ε ≤ 1 →
      ClearDisk c (k+m*(k+1)) (‖critical k c‖^2/L^(m+1)) := by
  obtain ⟨d,θ,p,q,H⟩ := select b t e u₀
  obtain ⟨W,a,G⟩ := longer b (show 1 ≤ T+1 by linarith) q
  let L := max (1/d) (W^((u₀+1)+1))
  have J : 1 < L := (one_lt_pow₀ a (Nat.succ_ne_zero _)).trans_le (le_max_right _ _)
  have v := zero_lt_one.trans J
  have u := zero_lt_one.trans a
  refine ⟨L,J,?_⟩
  intro c k m ε R s y f h
  have F : 1/d ≤ L^(m+1) := (le_max_left _ _).trans (le_self_pow₀ J.le (Nat.succ_ne_zero _))
  have P := (mul_le_mul_of_nonneg_right F f.le).trans h
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ p,one_mul] at P
  obtain ⟨i,j,z,U⟩ := H s y P
  have Y : W^(m*(u₀+1)+1) ≤ L^(m+1) := by
    apply le_trans _ (pow_le_pow_left₀ (show 0 ≤ W^((u₀+1)+1) by positivity) (le_max_right _ _) (m+1))
    rw [← pow_mul]
    apply pow_le_pow_right₀ a.le
    rw [Nat.mul_comm ((u₀+1)+1),Nat.succ_mul,Nat.mul_succ m (u₀+1)]
    omega
  have X := G s y.2.1 z f ((mul_le_mul_of_nonneg_right Y f.le).trans h)
  have Z := norm_pos_iff.mpr (s.no_center k)
  refine earlier_disk X ?_ (by positivity) (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) Y)
  rw [Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left m U) _

public theorem shield_of_disk (o : ClearDisk c n (r^2/A)) (p : 0 < A) :
    WideFlat.Shield c n r A := by
  rintro z ⟨j,l,g⟩
  by_contra! f
  exact o.avoids j l z (mem_ball.mpr ((lt_div_iff₀ p).mpr
    ((mul_comm _ _).le.trans_lt f))) g

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
