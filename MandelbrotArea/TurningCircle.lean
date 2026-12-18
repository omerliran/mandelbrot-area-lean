module

public import MandelbrotArea.SelectedSigns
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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A sign change for a conformal image of a circle

Divide the normalized linear function in the image by its single
zero at the center in the source. The remaining nonzero analytic
factor has a single-valued square root on the whole source disk.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


@[expose] public def phase (t : ℝ) := Complex.exp ((↑(π*t) : ℂ)*Complex.I)
@[expose] public def circle (p z : ℂ) (t : ℝ) := p+(z-p)*phase t ^ 2

public lemma phase_cont : Continuous phase :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)

public lemma circle_cont (p z) : Continuous (circle p z) :=
  continuous_const.add (continuous_const.mul (phase_cont.pow 2))

public lemma radius (p z) (t : ℝ) : dist (circle p z t) p = dist z p := by
  rw [circle,dist_eq_norm,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_pow,phase,
    Complex.norm_exp_ofReal_mul_I,one_pow,mul_one]

public lemma phase_zero : phase 0 = 1 := by simp [phase]
public lemma phase_one : phase 1 = -1 := by simp [phase,Complex.exp_pi_mul_I]

public lemma start (p z : ℂ) : circle p z 0 = z := by simp [circle,phase_zero]
public lemma finish (p z : ℂ) : circle p z 1 = z := by simp [circle,phase_one]

public theorem turn (p' : 0 < R) (v : z ∈ ball p R) (l : z ≠ p) (d : b ∉ ball p R)
    (a : AnalyticOnNhd ℂ g (ball p R)) (i : InjOn g (ball p R))
    (u : MapsTo g (ball p R) (ball p R)) (e : g p = p) :
    ∃ F : ℝ → ℂ × ℂ, Continuous F ∧ (∀ t, (F t).1 = g (circle p z t)) ∧
      (∀ t, (F t).2 ^ 2 = factor b (F t).1 p) ∧ F 1 = change (F 0) := by
  let H := fun x ↦ (z-p)*dslope g p x/(g x-b)
  have b' (x) (q : x ∈ ball p R) : g x-b ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ d (h ▸ u q))
  have A : AnalyticOnNhd ℂ H (ball p R) := fun x q ↦
    (analyticAt_const.mul (a x q).dslope).div ((a x q).sub analyticAt_const) (b' x q)
  have s (x) : (x-p)*dslope g p x = g x-p := by
    simpa only [smul_eq_mul,e] using sub_smul_dslope g p x
  have t (x) (q : x ∈ ball p R) : H x ≠ 0 := by
    apply div_ne_zero _ (b' _ q)
    refine mul_ne_zero (sub_ne_zero.mpr l) ?_
    by_cases h : x = p
    · rw [h,dslope_same]
      exact i.deriv_ne_zero isOpen_ball (mem_ball_self p') (a _ (mem_ball_self p'))
    intro j
    have r := s x
    rw [j,mul_zero] at r
    exact h (i q (mem_ball_self p') ((sub_eq_zero.mp r.symm).trans e.symm))
  obtain ⟨G,o,_,w⟩ := A.exists_root t (n:=2) (by decide)
  have y (t) : circle p z t ∈ ball p R := by rw [mem_ball,radius]; exact v
  have h (f : ℂ → ℂ) (m : AnalyticOnNhd ℂ f (ball p R)) :
      Continuous (fun t ↦ f (circle p z t)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (m _ (y t)).continuousAt.comp (circle_cont _ _).continuousAt
  refine ⟨fun t ↦ (g (circle p z t),phase t * G (circle p z t)),(h g a).prodMk
    (phase_cont.mul (h G o)),fun _ ↦ rfl,fun t ↦ ?_,?_⟩
  · dsimp only
    rw [mul_pow,← w _ (y t),factor,← s]
    unfold H
    rw [circle,add_sub_cancel_left]
    ring
  simp [change,phase_zero,phase_one,start,finish]

end
end MandelbrotArea.Periods.Renorm.Separation
