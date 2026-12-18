module

public import MandelbrotArea.DiskJetExtension
public import MandelbrotArea.RealDiameters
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
# The inverse coordinate takes a left half-plane into a disk
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

open Doubling

@[expose] public def complexBeta (z : ℂ) := (1 + rightRoot (1-4*z))/2
@[expose] public def complexCoord (z : ℂ) := (complexBeta z)⁻¹

public lemma four_positive (h : z.re ≤ 0) : 0 < ((1:ℂ)-4*z).re := by
  norm_num
  linarith

public lemma root_estimate (h : z.re ≤ 0) :
    √(1-4*z.re) ≤ (rightRoot (1-4*z)).re := by
  obtain ⟨y,p,u⟩ := right_choice (four_positive h)
  have b : 0 < y.re := p
  rw [← u,right_square b,Real.sqrt_le_iff]
  have r := congrArg Complex.re u
  rw [sq,Complex.mul_re] at r
  norm_num at r
  exact ⟨b.le,by nlinarith [sq_nonneg y.im]⟩

public lemma beta_estimate (h : z.re ≤ 0) :
    β z.re ≤ ‖complexBeta z‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  unfold complexBeta β
  rw [Complex.div_ofNat_re,Complex.add_re,Complex.one_re]
  exact div_le_div_of_nonneg_right (add_le_add_right (root_estimate h) _) (by norm_num)

public lemma complexCoord_analytic (h : z.re ≤ 0) :
    AnalyticAt ℂ complexCoord z := by
  have p : complexBeta z ≠ 0 := norm_pos_iff.mp ((beta_pos h).trans_le (beta_estimate h))
  have d : AnalyticAt ℂ (fun w ↦ rightRoot (1-4*w)) z :=
    (right_analytic (four_positive h)).comp (f:=fun w : ℂ ↦ 1-4*w) (by fun_prop)
  have b : AnalyticAt ℂ complexBeta z := (analyticAt_const.add d).div_const
  exact b.inv p

public lemma coord_disk (h : a ≤ 0) (v : z.re < a) :
    complexCoord z ∈ ball (0:ℂ) (coord a) := by
  have u := v.le.trans h
  rw [mem_ball,dist_zero_right,complexCoord,norm_inv]
  exact lt_of_le_of_lt (inv_anti₀ (beta_pos u) (beta_estimate u)) (coord_inc v h)

public lemma coord_real (h : t ≤ 0) : complexCoord t = ↑(coord t) := by
  have p : 0 < 1-4*t := by linarith
  have k : 0 < (↑(√(1-4*t)):ℂ).re := Real.sqrt_pos.mpr p
  have d : (↑(√(1-4*t)):ℂ)^2 = 1-4*(t:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt p.le]
    push_cast
    rfl
  rw [complexCoord,complexBeta,← d,right_square k,coord,β]
  push_cast
  rfl

public lemma disk_to_left (h : z ∈ ball (t:ℂ) (a-t)) : z.re < a := by
  rw [mem_ball,dist_eq_norm] at h
  have d := (Complex.re_le_norm _).trans_lt h
  rw [Complex.sub_re,Complex.ofReal_re] at d
  linarith

end Radical

end
end MandelbrotArea.Rigidity.Segment
