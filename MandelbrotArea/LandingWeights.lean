module

public import MandelbrotArea.LandingMinimum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Spatial decay of the normalized reciprocal derivatives
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}

variable {u : ℝ}

@[expose] public def wt (c : ℂ) (u : ℝ) (n q : ℕ) := cost c u n / cost c u q

namespace Minimum
variable (t : Minimum c u n) (s : InfiniteReturns c)
include t s

public lemma interval (q : ℕ) : wt c u n q ∈ Icc (0:ℝ) 1 :=
  ⟨(div_pos (cost_pos s t.tilt.le _) (cost_pos s t.tilt.le _)).le,
    (div_le_one (cost_pos s t.tilt.le _)).mpr (t.lower _)⟩

public lemma peak : wt c u n n = 1 := div_self (cost_pos s t.tilt.le n).ne'

public lemma step (q : ℕ) :
    wt c u n q = 2 * size c (q+1) * u * wt c u n (q+1) := by
  have p := cost_pos s t.tilt.le q
  have g := cost_pos s t.tilt.le (q+1)
  have h : cost c u (q+1) = (2*size c (q+1)*u)*cost c u q := by
    rw [cost,cost,pow_succ,dyn_succ,norm_mul,norm_mul,Complex.norm_two,size,zero_start]
    ring
  rw [wt,wt,← mul_div_assoc,div_eq_div_iff p.ne' g.ne',h]
  ring

public lemma decay (p : ℕ) (v : 0 < r) (d : Fast c r ((2*10^60)^p)) (q : ℕ) :
    r^p * wt c u n q ≤ size c q^p + r^p * cost c u n := by
  have g := cost_pos s t.tilt.le n
  have h := cost_pos s t.tilt.le q
  have w : 0 ≤ size c q := norm_nonneg _
  by_cases l : 1 ≤ cost c u q
  · have y : wt c u n q ≤ cost c u n := div_le_self g.le l
    exact (mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ r^p)).trans
      (le_add_of_nonneg_left (by positivity))
  have b : 0 < q := Nat.pos_of_ne_zero fun e ↦ l (by simp [e,cost,first])
  apply le_add_of_le_of_nonneg _ (by positivity)
  rcases le_or_gt r (size c q) with f|f
  · exact (mul_le_of_le_one_right (by positivity) (t.interval s _).2).trans
      (pow_le_pow_left₀ v.le f _)
  have k : ‖dyn c q‖ ≤ (2*10^60)^p :=
    ((cost_base t.tilt.le q).trans (le_of_not_ge l)).trans
      (one_le_pow₀ (by norm_num))
  obtain ⟨i,_,m,a,_,x⟩ := d.descend s le_rfl k b f
  rw [wt,← mul_div_assoc,div_le_iff₀ h]
  calc
    r^p * cost c u n ≤ size c i^p * cost c u i :=
      mul_le_mul (pow_le_pow_left₀ v.le a p) (t.lower i) g.le (pow_nonneg (v.le.trans a) p)
    _ = u^i * (size c i^p * ‖dyn c i‖) := by rw [cost]; ring
    _ ≤ u^q * (size c q^p * ‖dyn c q‖) :=
      mul_le_mul (pow_le_pow_right₀ t.tilt.le m.le) x.le
        (by have := v.trans_le a;positivity) (pow_nonneg (by linarith [t.tilt]) _)
    _ = _ := by rw [cost]; ring

end Minimum

end Landing

end
end MandelbrotArea.Periods.Ramified
