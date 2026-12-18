module

public import MandelbrotArea.ReciprocalChain
public import MandelbrotArea.CenterClearance
import Ray.Koebe.Gronwall
import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform signed moments at every exact center
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open Renorm.Visits

public lemma chain_close (h : FirstHit a n) (l : r < 1) :
    ∃ f, Chain a n f ∧ chart a f n 0 = 0 ∧ first (chart a f n) = 0 ∧
      r < ‖dyn a n‖^2 * ‖deriv f 0‖ := by
  obtain ⟨g,d,t⟩ := Free.radius h.hit h.earlier l
  obtain ⟨f,b,i,x,y⟩ := d.lifted h.hit
  have j : Chain a n f := ⟨⟨b,i⟩,x,fun u hu v hv e ↦
    d.inj hu hv ((y u hu).symm.trans (Eq.trans e (y v hv)))⟩
  have e : chart a f n =ᶠ[𝓝 0] g := mem_of_superset (ball_mem_nhds _ one_pos) y
  have z := e.deriv_eq
  rw [j.slope] at z
  refine ⟨f,j,(j.origin n).trans h.hit,?_,?_⟩
  · rw [(j.sheet le_rfl).lin,e.deriv.deriv_eq,d.second_zero]
    simp
  rw [← z,norm_mul] at t
  linarith only [t]

public theorem center_intervals (h : FirstHit a n) (p : i ≤ n) (q : j ≤ n) :
    ‖moment a 1 i - moment a 1 j‖ ≤ 4*‖dyn a n‖^2 ∧
    ‖moment a 2 i - moment a 2 j‖ ≤ 2*‖dyn a n‖^4 := by
  have u : ∀ᶠ t : ℝ in 𝓝[<] 1,
      ‖moment a 1 i - moment a 1 j‖*t ≤ 4*‖dyn a n‖^2 ∧
      ‖moment a 2 i - moment a 2 j‖*t^2 ≤ 2*‖dyn a n‖^4 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds] with t l b
    obtain ⟨f,y,_,_,s⟩ := chain_close h (show t < 1 from l)
    obtain ⟨w,z⟩ := y.bounds p q
    constructor
    · linarith only [mul_le_mul_of_nonneg_left w (sq_nonneg ‖dyn a n‖),
        mul_le_mul_of_nonneg_left s.le (norm_nonneg (moment a 1 i - moment a 1 j))]
    linarith only [mul_le_mul_of_nonneg_left z (show 0 ≤ ‖dyn a n‖^4 by positivity),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b.le s.le 2)
        (norm_nonneg (moment a 2 i - moment a 2 j))]
  constructor
  · simpa using le_of_tendsto
      ((tendsto_const_nhds (x:=‖moment a 1 i - moment a 1 j‖)).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1))) (u.mono fun _ v ↦ v.1)
  simpa using le_of_tendsto
    ((tendsto_const_nhds (x:=‖moment a 2 i - moment a 2 j‖)).mul
      ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1)).pow 2))
      (u.mono fun _ v ↦ v.2)

public theorem center_prefix (h : FirstHit a n) (p : i ≤ n) :
    ‖moment a 1 i‖ ≤ 4*‖dyn a n‖^2 ∧ ‖moment a 2 i‖ ≤ 2*‖dyn a n‖^4 := by
  have e := (center_intervals h p (Nat.zero_le _)).2
  refine ⟨?_,by simpa [moment] using e⟩
  simpa [moment] using (center_intervals h p (Nat.zero_le _)).1

public theorem center_tail (h : FirstHit a n) (p : i ≤ n) :
    ‖moment a 1 i - moment a 1 n‖ ≤ 2*‖dyn a n‖^2 := by
  by_contra! k
  have y : 0 < ‖moment a 1 i - moment a 1 n‖ := lt_of_le_of_lt (by positivity) k
  obtain ⟨f,s,_,u,t⟩ := chain_close h ((div_lt_one y).mpr k)
  rw [(s.record le_rfl).1,sub_eq_zero] at u
  have j := (s.sheet p).norm_first
  rw [(s.record p).1,u,← sub_mul,norm_mul,norm_sub_rev] at j
  rw [div_lt_iff₀ y] at t
  linarith only [t,mul_le_mul_of_nonneg_right j (sq_nonneg ‖dyn a n‖)]

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
