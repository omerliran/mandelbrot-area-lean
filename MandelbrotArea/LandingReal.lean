module

public import MandelbrotArea.LandingCases
public import MandelbrotArea.MarkOrder
public import MandelbrotArea.SpanSynchronization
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
# A bounded preimage on every real renormalization level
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

open Renorm.RealBounds
variable {t r : ℝ}

/-- A real preimage at the given level, strictly closer to zero
than every intermediate point of its orbit. -/
public theorem on_row (h : Row t q) :
    ∃ u : ℝ, 0 < u ∧ u ≤ |Q t q| ∧
      (∀ j, 0 < j → j < q → |Q t q| < ‖(quad (t:ℂ))^[j] (u:ℂ)‖) ∧
      Shadow t q (quad t u) ∧ Slow (t:ℂ) (u:ℂ) q 32 1 := by
  obtain ⟨w,b⟩ := (distinguished h).exists
  let u := Real.sqrt (w.re-t)
  have pos : 0 < u := Real.sqrt_pos.mpr (sub_pos.mpr (b.right h))
  have sqr : u^2 = w.re-t := Real.sq_sqrt (sub_nonneg.mpr (b.right h).le)
  have bound : u ≤ |Q t q| := by
    have z := (b.inside h one_pos h.pos).2
    rw [start_hi] at z
    change w.re ≤ _ at z
    apply (sq_le_sq₀ pos.le (abs_nonneg _)).mp
    rw [sqr,sq_abs]
    linarith
  have eq : quad (t:ℂ) u = w := by
    rw [quad,← Complex.ofReal_pow,sqr,Complex.ofReal_sub,sub_add_cancel,b.value_real h]
  have large : ∀ j, 0 < j → j < q → |Q t q| < ‖(quad (t:ℂ))^[j] (u:ℂ)‖ := by
    intro j p v
    have d := b.inside h p v.le
    have y : |Q t q| < |realMark t w j| := by
      rcases h.sides p v with e|e
      · exact (e.trans_le d.1).trans_le (le_abs_self _)
      · exact lt_of_lt_of_le (neg_lt_neg_iff.mp (by simpa using d.2.trans_lt e))
          (neg_le_abs _)
    apply y.trans_le
    rw [← Nat.sub_add_cancel p,iterate_succ_apply,eq]
    exact Complex.abs_re_le_norm _
  have r := h.pos
  have un : ‖(u:ℂ)‖ = u := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
  refine ⟨u,pos,bound,large,eq.symm ▸ b,?_,?_,?_⟩
  · rw [← Nat.sub_add_cancel r,iterate_succ_apply,eq,b.ends]
  · intro j l
    rw [one_mul]
    rcases j with _|j
    · exact le_rfl
    rw [un]
    exact bound.trans (large _ (Nat.succ_pos _) l).le
  · rw [← Nat.sub_add_cancel r,first_weight,eq,un]
    change realWeight t w q * (2*u) ≤ _
    have d : 0 ≤ realWeight t w q := norm_nonneg _
    linarith only [b.scale h,mul_le_mul_of_nonneg_left bound d]

public theorem small_rows (s : InfiniteReturns (t:ℂ)) (b : 0 < r) :
    ∀ᶠ q in atTop, Row t q → |Q t q| < r := by
  obtain ⟨j,d⟩ := recurrent s b
  rw [crit_Q,Complex.norm_real,Real.norm_eq_abs] at d
  filter_upwards [eventually_gt_atTop (j+1)] with q v h
  exact (h.record.earlier (j+1) (Nat.succ_pos _) v).trans d

public theorem real_supply (s : InfiniteReturns (t:ℂ)) : Supply (t:ℂ) 32 := by
  intro δ d
  have u := Envelope.infinite_iff.mp s
  obtain ⟨q,f,k⟩ := (u.and_eventually (small_rows s d)).exists
  have h : Row t q := ⟨u,Or.inr f⟩
  obtain ⟨y,p,l,_,_,e,a,b⟩ := on_row h
  refine ⟨q,h.pos,y,?_,e,?_,b⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
    exact l.trans_lt (k h)
  intro j v
  exact (a j v).trans (by gcongr;norm_num)

public theorem real_synchronized (s : InfiniteReturns (t:ℂ)) (k : ¬ Ample (t:ℂ)) :
    Synchronized (t:ℂ) 32 :=
  (real_supply s).synchronized s k (by norm_num)

end Landing

end
end MandelbrotArea.Periods.Ramified
