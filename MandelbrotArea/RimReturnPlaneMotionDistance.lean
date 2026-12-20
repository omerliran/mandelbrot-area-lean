module

public import MandelbrotArea.RimReturnPlaneMotionVisible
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
# A relative distance bound for preimages at later depths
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
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
/-- Through any fixed number of additional lags, the first marked
visit stays a definite relative distance from every earlier preimage
of zero, including those newly added. -/
public theorem precritical_distance (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (m : ℕ) :
    ∃ d K : ℝ, 0 < d ∧ 1 ≤ K ∧ ∀ {c : ℂ} {k i j : ℕ} {ε : ℝ},
      InfiniteReturns c → Shielded c k B → Revisit c k i j T η ε → ε ≤ d →
      ∀ h, h+i ≤ k+m*(j-i) → ∀ z, (quad c)^[h] z = 0 →
        ‖critical i c‖ ≤ K*dist (critical i c) z := by
  obtain ⟨A,a,U⟩ := FlightWindow.source b₀
  obtain ⟨L,l,V⟩ := lag_clear b₀ t e
  have p := one_pos.trans_le a
  have q := one_pos.trans_le t
  have r := zero_lt_one.trans l
  have w := one_le_pow₀ l.le (n:=m+1)
  let ν := 1/(16*L^(m+1))
  have u : 0 < ν := by unfold ν; positivity
  have y : 16*ν ≤ 1 := by
    unfold ν
    field_simp
    linarith only [w]
  let β := ν*η/(16*T*A)
  have P : 0 < β := by unfold β; positivity
  refine ⟨1/L^(m+1),max 1 (T/β),by positivity,le_max_left ..,?_⟩
  intro c k i j ε s g z f h h₀ x X
  have O := U s g (norm_nonneg _)
  have W := V s g z ((le_div_iff₀' (by positivity : 0 < L^(m+1))).mp f)
  have Z : β < dist x (critical i c)/‖critical k c‖ := by
    by_contra! Y
    obtain ⟨y₀,j₀,m₀⟩ := lift_point t a u y O (z.first.le.trans z.last) z.strong z.bounded Y
    have C : ν*(‖critical k c‖^2/A) ≤ ‖critical k c‖^2/L^(m+1) := by
      unfold ν
      field_simp
      nlinarith only [a,sq_nonneg ‖critical k c‖,
        mul_le_mul_of_nonneg_left a (sq_nonneg ‖critical k c‖)]
    apply W.avoids _ h₀ _ (ball_subset_ball C j₀)
    rw [iterate_add_apply,m₀,X]
  rw [lt_div_iff₀ O.pos,dist_comm] at Z
  have g₀ := z.bounded
  rw [Moment.point,norm_div,div_le_iff₀ O.pos] at g₀
  apply g₀.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 (T/β)) dist_nonneg)
  rw [div_mul_eq_mul_div,le_div_iff₀ P]
  linarith only [mul_lt_mul_of_pos_left Z q]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
