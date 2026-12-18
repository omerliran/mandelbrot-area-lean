module

public import MandelbrotArea.RamifiedRatios
public import MandelbrotArea.BackwardRecords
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
# Lower estimates for the derivative at the center and along the outer annulus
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

public lemma comparable.center (h : comparable c z n K) (k : 1 ≤ K)
    (s : NoShort c n) (e : (quad c)^[n] z = 0) :
    1 ≤ (1+10^59*K)*‖mulAt c z n‖ := by
  have l := one_pos.trans_le k
  cases n with
  | zero => simp [mulAt,orbit]; positivity
  | succ n =>
    have a := Backward.nonzero s e
    have p : 0 < ‖z‖/K := div_pos a l
    have b : Backward.Clear c (quad c z) n (‖z‖/K) := by
      intro j v
      rw [← iterate_succ_apply,div_le_iff₀ l,mul_comm]
      exact h (j+1) (Nat.succ_lt_succ v)
    have d := Backward.uniform_bound b s p a e
    apply le_of_mul_le_mul_left _ p
    rw [mul_one,← mul_assoc,mul_add,mul_one,mul_left_comm,div_mul_cancel₀ _ l.ne']
    exact d

public lemma comparable.outside (h : comparable c z n K) (k : 1 ≤ K)
    (p : 0 < ε) (v : ε ≤ 1/2) (a : Outside c n ε) (j : 0 < n)
    (e : (quad c)^[n] z = 0) (l : z ≠ 0) :
    1 ≤ 10^60*K/ε * ‖mulAt c z n‖ := by
  have b := one_pos.trans_le k
  have w := norm_pos_iff.mpr l
  let r := ‖z‖/K
  have d : 0 < r := div_pos w b
  have f : Flight c z n (ε*r/10^60) (r^2) ε := by
    refine ⟨by positivity,by positivity,v,?_,a,e,?_⟩
    · have u : ε^2 ≤ ε := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg r)]
    intro i t
    exact pow_le_pow_left₀ d.le ((div_le_iff₀ b).mpr (by rw [mul_comm]; exact h i t)) _
  have u := f.separates (y := 0) (.inl ⟨0,j,rfl⟩)
  rw [dist_zero_right] at u
  have x : ε*r ≤ 10^60 * (‖mulAt c z n‖*‖z‖) := by
    linarith only [u,mul_pos p d]
  unfold r at x
  rw [← mul_div_assoc,div_le_iff₀ b] at x
  rw [div_mul_eq_mul_div,le_div_iff₀ p,one_mul]
  apply le_of_mul_le_mul_right _ w
  convert x using 1
  ring

end
end MandelbrotArea.Periods.Ramified
