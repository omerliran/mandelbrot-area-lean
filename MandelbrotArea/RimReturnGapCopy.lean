module

public import MandelbrotArea.RimReturnGapChart
import Ray.Analytic.Log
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
# A close return to the critical value forces a derivative lower bound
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
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

public lemma copy_slope (h : Expansion.Pullback c y n R g) (o : g 0 = c)
    (l : i ≤ n) (p : ‖v‖ ≤ 1/2) :
    ‖mulAt c (g v) i‖ ≤ 256 * ‖dyn c i‖ := by
  have a : v ∈ disk := mem_ball_zero_iff.mpr (by linarith only [p])
  have b : (1:ℝ)/2 < 1 := by norm_num
  have X := (Overlap.compact (prefix_sheet h l) b p).2
  rw [origin_slope h o,prefix_slope h i a] at X
  have Y := (Overlap.compact (show Sheet g from ⟨h.ana,h.inj⟩) b p).1
  have Z := (h.pos.trans_eq (chart_size h o).symm)
  apply le_of_mul_le_mul_right _ (pos_of_mul_pos_right Z (norm_nonneg _))
  linarith only [X,mul_le_mul_of_nonneg_right Y (norm_nonneg (mulAt c (g v) i))]

/-- A nearby later point copies the derivative at each prefix,
even if the new total duration exceeds the original one. -/
public theorem copy (h : Expansion.Pullback c y n R g) (o : g 0 = c)
    (l : i ≤ n) (b : 8*dist (critical j c) c < ‖deriv g 0‖) :
    ‖dyn c (i+j)‖ ≤ 256 * ‖dyn c i‖ * ‖dyn c j‖ := by
  obtain ⟨v,_,p,e⟩ := inner_cover h (x:=critical j c) (by rwa [o])
  have A := copy_slope h o l p
  rw [e] at A
  have E : dyn c (i+j) = mulAt c (critical j c) i * dyn c j := by
    rw [critical_eq]; exact NeutralCycle.weight_add c c i j
  rw [E,norm_mul]
  exact mul_le_mul_of_nonneg_right A (norm_nonneg _)

/-- The prefix has multiplier bounded by eight times the record.
Consequently all close copies within the record time have starting
derivative at least the reciprocal of 2048 A. -/
public theorem copy_lower (h : Expansion.Pullback c y n R g) (o : g 0 = c)
    (p : 0 < A) (v : Low c A n) (l : i+j ≤ n)
    (t : ‖dyn c i‖ ≤ 8*‖dyn c n‖)
    (b : 8*dist (critical j c) c < ‖deriv g 0‖) :
    1 ≤ 2048*A*‖dyn c j‖ := by
  have e := copy h o (show i ≤ n by omega) b
  have X := v _ l
  have T := pos_of_mul_pos_left (h.pos.trans_eq (chart_size h o).symm) (norm_nonneg _)
  apply le_of_mul_le_mul_right _ T
  linarith only [X,mul_le_mul_of_nonneg_left e p.le,
    mul_le_mul_of_nonneg_right t (mul_nonneg p.le (norm_nonneg (dyn c j)))]

public lemma square_distance (c : ℂ) (j : ℕ) :
    dist (critical (j+1) c) c = ‖critical j c‖^2 := by
  rw [critical_eq,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow,
    ← critical_eq]

/-- All earlier critical values up to the complementary time have
modulus bounded below on the square-root scale of the source chart. -/
public theorem copy_clear (h : Expansion.Pullback c y n R g) (o : g 0 = c)
    (p : 1 ≤ A) (v : Low c A n) (l : i+(j+1) ≤ n)
    (t : ‖dyn c i‖ ≤ 8*‖dyn c n‖) :
    ‖deriv g 0‖ ≤ 8192*A*‖critical j c‖^2 := by
  by_cases b : 8*dist (critical (j+1) c) c < ‖deriv g 0‖
  · have J := copy_lower h o (one_pos.trans_le p) v l t b
    have K := prefix_width h o (show j < n by omega)
    linarith only [mul_le_mul_of_nonneg_right J (norm_nonneg (deriv g 0)),
      mul_le_mul_of_nonneg_left K (zero_le_one.trans p)]
  rw [square_distance] at b
  linarith only [le_of_not_gt b,mul_le_mul_of_nonneg_right p (sq_nonneg ‖critical j c‖),
    sq_nonneg ‖critical j c‖]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
