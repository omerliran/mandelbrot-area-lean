module

public import MandelbrotArea.WronskianJets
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
# Three zero-free functions satisfying one affine relation

All three Wronskians coincide up to sign. Dividing by the product
of the functions gives a common factor that controls each one.
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Cartan
noncomputable section


variable {z w : ℂ} {r R d t B x M P : ℝ} {f g h F G H : ℂ → ℂ}

public structure Triple (F G H f g h : ℂ → ℂ) : Prop where
  left : LogPair F f
  right : LogPair G g
  top : LogPair H h
  relation : ∀ z ∈ ball (0:ℂ) 2, F z + G z = 1 + H z

@[expose] public def factor (F G H : ℂ → ℂ) (z : ℂ) :=
  wr F G z / (F z * G z * H z)

namespace Triple
variable (a : Triple F G H f g h)
include a

public lemma first (v : z ∈ ball (0:ℂ) 2) :
    deriv H z = deriv F z + deriv G z := by
  have e : H =ᶠ[𝓝 z] fun w ↦ F w+G w-1 := by
    filter_upwards [isOpen_ball.mem_nhds v] with w t
    rw [a.relation w t,add_sub_cancel_left]
  rw [e.deriv_eq,(((a.left.fun_ana _ v).differentiableAt.hasDerivAt.fun_add
    (a.right.fun_ana _ v).differentiableAt.hasDerivAt).sub_const 1).deriv]

public lemma second (v : z ∈ ball (0:ℂ) 2) :
    deriv (deriv H) z = deriv (deriv F) z + deriv (deriv G) z := by
  have e : deriv H =ᶠ[𝓝 z] fun w ↦ deriv F w+deriv G w :=
    (isOpen_ball.eventually_mem v).mono (fun _ t ↦ a.first t)
  rw [e.deriv_eq,((a.left.fun_ana _ v).deriv.differentiableAt.hasDerivAt.fun_add
    (a.right.fun_ana _ v).deriv.differentiableAt.hasDerivAt).deriv]

public lemma analytic : AnalyticOnNhd ℂ (factor F G H) (ball 0 2) := by
  intro z v
  have u := a.left.fun_ana _ v
  have b := a.right.fun_ana _ v
  exact ((u.deriv.mul b.deriv.deriv).sub (u.deriv.deriv.mul b.deriv)).div
    ((u.mul b).mul (a.top.fun_ana _ v))
    (mul_ne_zero (mul_ne_zero (a.left.nz v) (a.right.nz v)) (a.top.nz v))

public lemma at_zero : factor F G H 0 = wr F G 0 := by
  rw [factor,a.left.zero,a.right.zero,a.top.zero,one_mul,one_mul,div_one]

public theorem products (v : z ∈ ball (0:ℂ) 2) (l : 1 ≤ P)
    (u : Jet f z P) (b : Jet g z P) (y : Jet h z P) :
    ‖F z * factor F G H z‖ ≤ 4*P^3 ∧ ‖G z * factor F G H z‖ ≤ 4*P^3 ∧
      ‖H z * factor F G H z‖ ≤ 4*P^3 := by
  have m : wr F G z = wr H G z := by rw [wr,wr,a.first v,a.second v]; ring
  have n : wr F G z = wr F H z := by rw [wr,wr,a.first v,a.second v]; ring
  have s := norm_pos_iff.mpr (a.left.nz v)
  have t := norm_pos_iff.mpr (a.right.nz v)
  have p := norm_pos_iff.mpr (a.top.nz v)
  simp only [factor,norm_mul,norm_div,← mul_div_assoc,div_le_iff₀ (show
    0 < ‖F z‖*‖G z‖*‖H z‖ by positivity)]
  refine ⟨?_,?_,?_⟩
  · rw [m]
    linarith only [mul_le_mul_of_nonneg_left (a.top.bound a.right v l y b) s.le]
  · rw [n]
    linarith only [mul_le_mul_of_nonneg_left (a.left.bound a.top v l u y) t.le]
  linarith only [mul_le_mul_of_nonneg_left (a.left.bound a.right v l u b) p.le]

public lemma bound (v : z ∈ ball (0:ℂ) 2) (l : 1 ≤ P)
    (u : Jet f z P) (b : Jet g z P) (y : Jet h z P) :
    ‖factor F G H z‖ ≤ 12*P^3 := by
  obtain ⟨m,n,k⟩ := a.products v l u b y
  let t := factor F G H z
  have e : t = F z*t + G z*t - H z*t := by
    rw [← add_mul,a.relation _ v,add_mul,one_mul,add_sub_cancel_right]
  change ‖t‖ ≤ _
  conv => lhs; rw [e]
  apply (norm_sub_le _ _).trans
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add m n)) k).trans_eq (by ring)

end Triple

end
end MandelbrotArea.Cartan
