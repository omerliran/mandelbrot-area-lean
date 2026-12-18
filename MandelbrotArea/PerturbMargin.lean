module

public import MandelbrotArea.PerturbRotation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Margins and zero multipliers inside the confined region
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

public lemma Small.margin (h : Small F) (p : ‖a‖ ≤ 5) (l : ‖x‖ ≤ 5)
    (q : ‖act F a x‖ ≤ 5) : ‖x‖ < 4 := by
  have d : ‖act F a x - x^2 - a‖ ≤ 1/8 := h.err _ (p.trans (by norm_num)) _
    (by rw [norm_pow]; nlinarith [norm_nonneg x])
  have b : ‖x^2‖ ≤ ‖act F a x‖ + (‖act F a x - x^2 - a‖ + ‖a‖) := by
    have k := norm_sub_le (act F a x) (act F a x-x^2-a+a)
    rw [show act F a x-(act F a x-x^2-a+a)=x^2 by ring] at k
    exact k.trans (add_le_add le_rfl (norm_add_le _ _))
  rw [norm_pow] at b
  nlinarith only [b,p,d,q]

public lemma Confined.tight (h : Confined F a x) : ‖x‖ < 4 :=
  h.small.margin h.param h.start (h.bound 1)

public lemma Confined.interior (h : Confined F a 0) : ‖a‖ < 4 := by
  have b : ‖act F a 0‖ < 4 := (h.shift 1).tight
  have v : ‖act F a 0 - a‖ ≤ 1/8 := by
    simpa [act] using h.small.err a (h.param.trans (by norm_num)) 0 (by norm_num)
  have d : ‖act F a 0‖^2 ≤ 5 + (1/8 + 5) := by
    let y := act F a 0
    have m : ‖act F a y - y^2 - a‖ ≤ 1/8 :=
      h.small.err a (h.param.trans (by norm_num)) _ (by
        rw [norm_pow];unfold y;nlinarith [norm_nonneg (act F a 0)])
    have q : ‖act F a y‖ ≤ 5 := h.bound 2
    have p := norm_sub_le (act F a y) (act F a y-y^2-a+a)
    rw [show act F a y-(act F a y-y^2-a+a)=y^2 by ring,norm_pow] at p
    exact p.trans (add_le_add q ((norm_add_le _ _).trans (add_le_add m h.param)))
  have j := norm_le_norm_sub_add a (act F a 0)
  rw [norm_sub_rev] at j
  nlinarith only [d,v,j]

namespace Inside
variable (h : Inside F k a x)
include h

public lemma critical (e : x = 0) : mult F k a x = 0 := by
  have t := h.toConfined.chain (k-1) 1
  have d : mult F 1 a x = 0 := (h.small.slope_zero h.small_param h.start).mpr e
  rw [Nat.sub_add_cancel h.pos,d,mul_zero] at t
  exact t

public lemma critical_iff : mult F k a x = 0 ↔ ∃ i < k, (act F a)^[i] x = 0 := by
  constructor
  · contrapose!
    intro v
    suffices ∀ n ≤ k, mult F n a x ≠ 0 from this _ le_rfl
    intro n
    induction n with
    | zero => simp [mult]
    | succ n ih =>
      intro l
      rw [Nat.add_comm n 1,h.toConfined.chain]
      exact mul_ne_zero (mt (h.small.slope_zero h.small_param (h.bound n)).mp (v n l))
        (ih (by omega))
  · rintro ⟨i,_,e⟩
    rw [← h.weight i]
    exact (h.rotate i).critical e

end Inside

end
end MandelbrotArea.Periods.Perturbation
