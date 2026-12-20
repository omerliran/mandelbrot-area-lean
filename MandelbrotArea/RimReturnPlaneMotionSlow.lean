module

public import MandelbrotArea.RimReturnPlaneMotionTame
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
# Uniform comparison along the whole precritical orbit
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

/-- Small precritical points of bounded additional depth automatically
satisfy the size comparison along their full orbit. -/
public lemma comparable_of_disk (s : ClearDisk c n (‖u‖^2/L)) (l : 1 ≤ L)
    (p : 0 ≤ T) (h : m ≤ n) (g : (quad c)^[m] z = 0) (b₀ : ‖z‖ ≤ T*‖u‖) :
    Ramified.comparable c z m (T*L) := by
  have P := one_pos.trans_le l
  intro i q
  let w := (quad c)^[i] z
  have A : (quad c)^[m-i-1] (quad c w) = 0 := by
    rw [← iterate_succ_apply (quad c) (m-i-1) w,show (m-i-1).succ = m-i by omega]
    unfold w
    rw [← iterate_add_apply,Nat.sub_add_cancel q.le,g]
  have E : ‖u‖^2/L ≤ dist (quad c w) c := le_of_not_gt (fun v ↦
    s.avoids _ (by omega) _ (mem_ball.mpr v) A)
  have Q : dist (quad c w) c = ‖w‖^2 := by
    rw [dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
  rw [Q,div_le_iff₀ P] at E
  have U : ‖u‖ ≤ L*‖w‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_comm]
    exact E.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ l (by decide : 2 ≠ 0)) (sq_nonneg _))
  rw [mul_assoc]
  exact b₀.trans (mul_le_mul_of_nonneg_left U p)

public theorem slow_at_lag (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (p : 0 < θ) (m : ℕ) :
    ∃ d A : ℝ, 0 < d ∧ 1 ≤ A ∧ ∀ {c x : ℂ} {k i j : ℕ} {ε C : ℝ},
      InfiniteReturns c → Shielded c k B → Revisit c k i j T η ε → ε ≤ d →
      (quad c)^[m*(j-i)] x = 0 → dist x (critical i c) ≤ θ*‖critical k c‖ →
      ‖deriv ((quad c)^[m*(j-i)]) x‖ ≤ C → Ramified.Slow c x (m*(j-i)) C A := by
  obtain ⟨L,l,H⟩ := lag_clear b₀ t e
  have P := zero_lt_one.trans l
  have Q := one_pos.trans_le t
  refine ⟨1/L^(m+1),(T+θ)*L^(m+1),by positivity,
    one_le_mul_of_one_le_of_one_le (by linarith only [p,t]) (one_le_pow₀ l.le),?_⟩
  intro c x k i j ε C s w z y f g h
  refine ⟨f,?_,by rwa [(state _ _ _).2.deriv] at h⟩
  have W := H s w z ((le_div_iff₀' (by positivity : 0 < L^(m+1))).mp y)
  apply comparable_of_disk W (one_le_pow₀ l.le) (by positivity) (Nat.le_add_left _ _) f
  have j₀ := z.bounded
  rw [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center _))] at j₀
  have J := dist_triangle x (critical i c) 0
  rw [dist_zero_right,dist_zero_right] at J
  linarith only [J,g,j₀]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
