module

public import MandelbrotArea.RadicalPhase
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

/-!
# Transferring the normalized phase to the center and the distinguished branch
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

public lemma match_word (w : Row c q) (l : i < q-1) :
    word w.record.root q i = word c q i := by
  have e := w.record.same (i:=q-(i+1)) (by omega) (by omega)
  rcases mul_pos_iff.mp e with g|g
  · simp only [word,ite_eq_left g.1,ite_eq_left g.2]
  · simp only [word,ite_eq_right (not_lt.mpr g.1.le),ite_eq_right (not_lt.mpr g.2.le)]

public lemma match_pull (w : Row c q) (l : i < q) :
    pull (word w.record.root q) i c = mark q i c := by
  rw [← pull_word]
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [pull,match_word w (i:=i) (by omega),ih (by omega)]

public lemma weight_eq (h : Shadow t q z) (l : i < q)
    (e : ∀ j < i, pull σ j t = mark q j t) :
    weight σ i t = D q i t ^ 2 := by
  induction i with
  | zero => simp [weight,D]
  | succ i ih =>
    rw [weight_succ,phase,ih (by omega) (fun j b ↦ e j (by omega)),
      e i (by omega),mark_step h (i:=i) (by omega),add_sub_cancel_right]
    simp only [D]
    ring

public lemma origin (w : Row c q) :
    phase (word w.record.root q) (q-1) c ≤ 128 := by
  obtain ⟨x,h,_⟩ := distinguished w
  have b : q-1 < q := by have := w.pos;omega
  rw [phase,weight_eq h b (fun j u ↦ match_pull w (u.trans b)),match_pull w b,start h w.pos]
  have v := sub_pos.mpr (h.right w)
  have l : ‖(c:ℂ)-x‖ = x.re-c := by
    rw [norm_sub_rev,← h.value_real w,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos v,Complex.ofReal_re]
  have d := h.phase w
  rw [phaseValue,l] at d
  rw [← sq_abs (D q (q-1) c),D_abs h w.pos]
  exact d

public lemma at_root (p : Hit a (n+1)) :
    Tendsto (fun t ↦ phase (word a (n+1)) n t / (a-t)) (𝓝[<] a)
      (𝓝 (deriv (height (n+1)) a)) := by
  have k := center p
  rw [Nat.add_sub_cancel] at k
  have y := weight_eq (σ:=word a (n+1)) (at_center p)
    (Nat.lt_succ_self n) (fun j _ ↦ pull_word _ _ _)
  rw [← endpoint p,slope,Nat.add_sub_cancel,← y]
  have d := velocity (at_center p) (i:=n) (Nat.lt_succ_self n)
  have f := d.congr_of_eventuallyEq (pull_local (word_signs _ _) k.1 k.2 (i:=n) le_rfl)
  have u := (hasDerivAt_iff_tendsto_slope.mp ((hasDerivAt_id' a).sub f)).mono_left
    (nhdsWithin_mono a (show Iio a ⊆ {a}ᶜ from fun _ h ↦ ne_of_lt h))
  refine (((weight_continuous (word a (n+1)) n).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).mul u).congr' ?_
  filter_upwards with t
  simp only [phase,slope_def_field,Pi.sub_apply,k.2,sub_self,sub_zero]
  rw [← neg_sub (a:=t) (b:=a),← neg_sub (a:=pull (word a (n+1)) n t) (b:=t),
    neg_div,div_neg,mul_div_assoc,mul_neg]

end Radical

end
end MandelbrotArea.Rigidity.Segment
