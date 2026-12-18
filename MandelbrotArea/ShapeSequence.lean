module

public import MandelbrotArea.ShapeOrbitGap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
A sequence with arbitrarily large isolation in multiplier coordinates
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

public theorem expanding_sequence (n : ℕ) :
    ∃ H : ↑components, period H = n+3 ∧
      Window H (baseRadius (n+2)) ∧ (5/4)^(n+2)/96 ≤ baseRadius (n+2)*jac H ∧
      ∃ a ∈ Ico (-2:ℝ) (-5/3), (central H).val = a ∧ Expands a (n+2) := by
  obtain ⟨a,t,e,u⟩ := real_expands n
  have v := u.first e
  obtain ⟨H,w,g⟩ := label_of_return (Nat.succ_pos (n+2))
    ((zero_start _ _).trans e) (by
      intro i p l
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
      rw [zero_start]
      exact v.earlier _ (Nat.lt_of_succ_lt_succ l))
  have y : Expands (central H).val (period H-1) := by
    rw [w,g,Nat.succ_sub_one]
    exact u
  have k := isolated y
  have j := jac_lower y
  rw [w,Nat.succ_sub_one] at k j
  refine ⟨H,w,k,?_,a,t,g,u⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left j (baseRadius_pos _).le)
  rw [baseRadius,show (25/4:ℝ) = 5*(5/4) by norm_num,mul_pow]
  exact le_of_eq (by field_simp; ring)

public theorem exists_family :
    ∃ U : ℕ → ↑components, (∀ n, period (U n) = n+3 ∧ Window (U n) (baseRadius (n+2))) ∧
      Tendsto (fun n ↦ baseRadius (n+2) * jac (U n)) atTop atTop := by
  choose U w h b _ using expanding_sequence
  refine ⟨U,fun n ↦ ⟨w n,h n⟩,?_⟩
  have p := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<5/4)
  exact tendsto_atTop_mono (fun n ↦ b n)
    ((p.comp (tendsto_add_atTop_nat 2)).atTop_div_const (by norm_num : (0:ℝ) < 96))

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
