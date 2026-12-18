module

public import MandelbrotArea.LocalCubicLapChart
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

/-!
# Transporting a derivative ratio through a common disk
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Laps
open Rate ReturnJet
variable {p w : ℂ} {U V : Set ℂ} {φ ψ f g : ℂ → ℂ}

/-- The two maps can be unrelated except for univalence on
the same disk. -/
public lemma transport (a : AnalyticOnNhd ℂ f disk) (b : AnalyticOnNhd ℂ g disk)
    (u : InjOn f disk) (v : InjOn g disk) (d : ‖w‖ < 1)
    (e : ‖deriv f 0‖ = R*‖deriv g 0‖) (h : 0 ≤ R) :
    (1-‖w‖)^4*‖deriv f w‖ ≤ (1+‖w‖)^4*(R*‖deriv g w‖) ∧
    (1-‖w‖)^4*(R*‖deriv g w‖) ≤ (1+‖w‖)^4*‖deriv f w‖ := by
  have t := sub_pos.mpr d
  have X := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (pow_pos t 3)).mp (Univalent.derivative_upper a u d)) t.le
  have Y := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (pow_pos t 3)).mp (Univalent.derivative_upper b v d)) (mul_nonneg h t.le)
  rw [e] at X
  have Z := (Univalent.recentered a u d).2
  rw [e] at Z
  constructor
  · linarith only [X,mul_le_mul_of_nonneg_left (Univalent.recentered b v d).2 (show 0 ≤ R*(1+‖w‖) by positivity)]
  linarith only [Y,mul_le_mul_of_nonneg_left Z (show 0 ≤ 1+‖w‖ by positivity)]

public lemma period_weight (h : Phase c p n) (i k : ℕ) :
    mulAt c (quad c p) (i+k*(n+1)) =
      mulAt c (quad c p) i * mulAt c p (n+1)^k := by
  have t : point c (quad c p) (n+1) = quad c p :=
    (show IsPeriodicPt (quad c) (n+1) p from h.cycle.fix).apply_iterate 1
  have e : mulAt c (quad c p) (n+1) = mulAt c p (n+1) :=
    NeutralCycle.weight_turn (Nat.succ_pos _) h.cycle.fix 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,NeutralCycle.weight_add,t,ih,e,pow_succ,mul_assoc]

public lemma chart_weight (h : Phase c p n) (b : AnalyticOnNhd ℂ g disk)
    (e : g 0 = quad c p) (i k : ℕ) :
    ‖deriv ((quad c)^[i+k*(n+1)] ∘ g) 0‖ =
      ‖mulAt c p (n+1)‖^k * ‖deriv ((quad c)^[i] ∘ g) 0‖ := by
  have t (m : ℕ) : deriv ((quad c)^[m] ∘ g) 0 =
      mulAt c (quad c p) m * deriv g 0 := by
    rw [deriv_comp _ (state _ _ _).2.differentiableAt
      (b _ Charts.center_mem).differentiableAt,e,(state _ _ _).2.deriv]
    rfl
  rw [t,t,period_weight h,norm_mul,norm_mul,norm_pow,norm_mul]
  ring

end Laps

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
