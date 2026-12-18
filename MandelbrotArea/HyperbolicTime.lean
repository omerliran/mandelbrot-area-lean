module

public import MandelbrotArea.OmittedGrowth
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
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Multiplicative time along a radius
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


@[expose] public def clock (s : ℝ) := (s-1)/(s+1)
@[expose] public def flow (u : ℂ) (s : ℝ) := u * clock s

public lemma clock_bounds (a : 1 ≤ s) : 0 ≤ clock s ∧ clock s < 1 := by
  have q : 0 < s+1 := by linarith
  exact ⟨div_nonneg (by linarith) q.le,(div_lt_one q).mpr (by linarith)⟩

public lemma clock_scale (a : 1 ≤ s) : (1+clock s)/(1-clock s) = s := by
  have q : 0 < s+1 := by linarith
  have e := (clock_bounds a).2
  rw [div_eq_iff (by linarith : 1-clock s ≠ 0)]
  unfold clock
  field_simp
  ring

public lemma clock_stretch (a : 1 ≤ s) : stretch (clock s) = s^2 := by
  rw [stretch,clock_scale a]

public lemma clock_quot (a : 1 ≤ s) (b : 1 ≤ t) :
    (clock s + clock t)/(1+clock s*clock t) = clock (s*t) := by
  have u : 0 < 1 + clock s*clock t :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (clock_bounds a).1 (clock_bounds b).1)
  rw [div_eq_iff u.ne']
  have e : 0 < s+1 := by linarith
  have v : 0 < t+1 := by linarith
  have x : 0 < s*t+1 := by nlinarith
  unfold clock
  field_simp
  ring

public lemma clock_inv (a : 0 ≤ t) (b : t < 1) :
    1 ≤ (1+t)/(1-t) ∧ clock ((1+t)/(1-t)) = t := by
  have p := sub_pos.mpr b
  have v := (one_le_div p).mpr (show 1-t ≤ 1+t by linarith)
  refine ⟨v,?_⟩
  rw [clock,div_eq_iff (by linarith : (1+t)/(1-t)+1 ≠ 0)]
  field_simp
  ring

public lemma flow_one (u : ℂ) : flow u 1 = 0 := by simp [flow,clock]
public lemma flow_two (u : ℂ) : flow u 2 = u*(1/3:ℂ) := by norm_num [flow,clock]
public lemma flow_norm (e : ‖u‖ = 1) (a : 1 ≤ s) : ‖flow u s‖ = clock s := by
  rw [flow,norm_mul,e,one_mul,Complex.norm_real,Real.norm_of_nonneg (clock_bounds a).1]
public lemma flow_inside (e : ‖u‖ = 1) (a : 1 ≤ s) : ‖flow u s‖ < 1 :=
  (flow_norm e a).trans_lt (clock_bounds a).2

public lemma flow_cont (u : ℂ) : ContinuousOn (flow u) (Ici 1) :=
  continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
    ((continuous_id'.sub continuous_const).continuousOn.div
      (continuous_id'.add continuous_const).continuousOn (fun x v ↦ by
        change x + 1 ≠ (0:ℝ); linarith [mem_Ici.mp v])))

public lemma flow_surj (z : ℂ) (l : ‖z‖ < 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ t : ℝ, 1 ≤ t ∧ flow u t = z := by
  by_cases q : z = 0
  · exact ⟨1,norm_one,1,le_rfl,(flow_one _).trans q.symm⟩
  have i := clock_inv (norm_nonneg z) l
  exact ⟨z/(‖z‖:ℂ),by simp [q],_,i.1,by rw [flow,i.2,div_mul_cancel₀ _ (by simp [q])]⟩

public lemma shift_flow (e : ‖u‖ = 1) (a : 1 ≤ s) (b : 1 ≤ t) :
    mobius (flow u s) (-(u*clock t)) = flow u (s*t) := by
  have d := Complex.conj_mul' u
  rw [e,Complex.ofReal_one,one_pow] at d
  have v : conj (flow u s) * (u * clock t) = ↑(clock s * clock t) := by
    unfold flow
    rw [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    linear_combination ((clock s:ℂ) * clock t)*d
  rw [mobius_def,mul_neg,sub_neg_eq_add,v,sub_neg_eq_add,flow,flow,
    ← clock_quot a b,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_one,
    ← mul_div_assoc,mul_add]

end
end MandelbrotArea.Univalent
