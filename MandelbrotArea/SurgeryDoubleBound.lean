module

public import MandelbrotArea.SurgeryDoublePair
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Controlling the return derivative by the preceding precritical pair
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Double

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture

open Shield

variable {T α : ℝ}


public lemma exp_sq (p : 1 ≤ A) : A^2 ≤ Real.exp (2*A) := by
  rw [two_mul,Real.exp_add,← sq]
  exact pow_le_pow_left₀ (zero_le_one.trans p)
    (by linarith only [Real.add_one_le_exp A]) 2

public lemma cap_log (p : 1 ≤ A) : Real.log (cap (Real.exp (2*A))) ≤ 98*A := by
  rw [cap,Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_exp,
    show (10000000000:ℝ) = 10^10 by norm_num,Real.log_pow]
  push_cast
  linarith only [p,Real.log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]

public lemma cap_bound (p₀ : 1 ≤ A) (d : Grid c p n A y w) (v : (quad c)^[n] p = p)
    (a : 0 < R) (r : dist y p ≤ A^2*R)
    (o : ∀ z ∈ ball p R, z ∉ Punctures.zeros c (2*n)) (l : x ∈ ball p (safe R/2)) :
    ‖deriv ((quad c)^[n]) x‖ < cap (Real.exp (2*A)) := by
  let f := fun z ↦ (quad c)^[n] (z+y)-y
  have k : AnalyticOnNhd ℂ f (ball (p-y) R) := fun z _ ↦
    ((iterate_entire c n _ (mem_univ _)).comp (analyticAt_id.add analyticAt_const)).sub
      analyticAt_const
  have h (z) (v : z ∈ ball (p-y) R) : z+y ∉ Punctures.zeros c (2*n) := by
    apply o
    rw [mem_ball,dist_eq_norm,show z+y-p=z-(p-y) by ring,← dist_eq_norm]
    exact v
  have m (z) (v : z ∈ ball (p-y) R) : f z ≠ 0 :=
    sub_ne_zero.mpr (pull d.first (h z v))
  have J (z) (v : z ∈ ball (p-y) R) : f z ≠ w-y :=
    fun e ↦ pull d.second (h z v) (sub_left_inj.mp e)
  have e : f (p-y) = p-y := by unfold f; rw [sub_add_cancel,v]
  have B := Real.exp_le_exp.mpr (show A ≤ 2*A by linarith only [p₀])
  have t : 1 ≤ Real.exp (2*A) := Real.one_le_exp (by linarith only [p₀])
  have i := cap_deriv k a m J e t
    (by rw [← dist_eq_norm,← dist_eq_norm,dist_comm p y]
        exact d.lower.trans (mul_le_mul_of_nonneg_right B dist_nonneg))
    (by rw [← dist_eq_norm,← dist_eq_norm,dist_comm p y]
        exact d.upper.trans (mul_le_mul_of_nonneg_right B dist_nonneg))
    (by rw [← dist_eq_norm,dist_comm]
        exact r.trans (mul_le_mul_of_nonneg_right (exp_sq p₀) a.le))
    (z:=x-y) (by rw [mem_ball,dist_sub_right]; exact l)
  have Z : deriv f (x-y) = (orbit c (x-y+y) n).2*1 :=
    (((state c (x-y+y) n).2.comp (x-y) ((hasDerivAt_id' (x-y)).add_const y)).sub_const y).deriv
  rw [Z,sub_add_cancel,mul_one] at i
  rwa [(state _ _ _).2.deriv]

end Double

end
end MandelbrotArea.Periods.Surgery
