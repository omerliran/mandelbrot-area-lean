module

public import MandelbrotArea.RescalePowerModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Uniform convergence for each fixed number of rescaled quadratic returns
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Powers
variable {C U₀ : ℝ}

public theorem step_error (j : ℕ) (p : 1 ≤ A) (q : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {n : ℕ}, critical n c ≠ 0 →
      Contacts.Deep c n B → ‖dyn c (n+1)‖ ≤ A →
      ‖sample n (j+1) c - quad (model n c) (sample n j c)‖ ≤ ε := by
  obtain ⟨L,T,b,t,F⟩ := sample_bound j p
  have g := one_pos.trans_le p
  have d := one_pos.trans_le t
  let η := ε/(T*A)^2
  have e : 0 < η := by unfold η;positivity
  let K := 1 + T^2*A + 3*(T^2*A)/η
  have v : 1 ≤ K := by unfold K; linarith only [show 0 < T^2*A by positivity,
    show 0 < 3*(T^2*A)/η by positivity]
  refine ⟨max L (1000*K),b.trans (le_max_left _ _),?_⟩
  intro c n o h u
  obtain ⟨r,U⟩ := chart o v (weaker h (le_max_right _ _))
  obtain ⟨y,w⟩ := F o (weaker h (le_max_left _ _)) u
  have m := model_size u
  rw [model,norm_mul] at m
  have a := norm_pos_iff.mpr o
  have j₀ : 0 < ‖dyn c n‖ :=
    pos_of_mul_pos_right (U.width.trans_eq U.size.symm) U.radius.le
  let x := critical (index n j) c
  have J₀ : dist (quad c x) c * ‖dyn c n‖ ≤ (T^2*A)*‖critical n c‖ := by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) y 2) j₀.le).trans
    linarith only [mul_le_mul_of_nonneg_left m (show 0 ≤ T^2*‖critical n c‖ by positivity)]
  have Z : dist (quad c x) c < r := by
    apply lt_of_mul_lt_mul_right _ j₀.le
    rw [U.size]
    exact J₀.trans_lt (mul_lt_mul_of_pos_right (by
      unfold K; linarith only [show 0 < 3*(T^2*A)/η by positivity]) a)
  have H : 3*dist (quad c x) c ≤ η*r := by
    apply le_of_mul_le_mul_right _ j₀
    rw [mul_assoc η,U.size]
    have l : 3*(T^2*A) ≤ K*η := (div_le_iff₀ e).mp (by
      unfold K;linarith only [show 0 < T^2*A by positivity])
    linarith only [J₀,mul_le_mul_of_nonneg_right l a.le]
  have Y := (Shape.square U Z H).1
  rw [quad,← sub_sub,sample,index_next,← critical_split]
  refine Y.trans ?_
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) w 2) e.le).trans
  exact (div_mul_cancel₀ ε (by positivity : (T*A)^2 ≠ 0)).le

public lemma compare_error (h : ‖x‖ ≤ T) (v : ‖x-y‖ ≤ η) (t : 0 < T) (g : η ≤ 1) :
    ‖quad c x - quad c y‖ ≤ (2*T+1)*η := by
  rw [show quad c x - quad c y = (x+y)*(x-y) by unfold quad;ring,norm_mul]
  have k := norm_sub_norm_le y x
  rw [norm_sub_rev] at k
  exact mul_le_mul ((norm_add_le x y).trans (by linarith only [v,g,k,h])) v
    (norm_nonneg _) (by positivity)

public theorem approximate (j : ℕ) (p : 1 ≤ A) (q : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {n : ℕ}, critical n c ≠ 0 →
      Contacts.Deep c n B → ‖dyn c (n+1)‖ ≤ A →
      ‖sample n j c - critical j (model n c)‖ ≤ ε := by
  induction j generalizing ε with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro c n _ _ _
    simpa [sample,index,model,critical] using q.le
  | succ j ih =>
    obtain ⟨L,T,b,t,F⟩ := sample_bound j p
    have y := mul_pos (one_pos.trans_le t) (one_pos.trans_le p)
    let η := min 1 (ε/2/(2*(T*A)+1))
    have e : 0 < η := by unfold η; positivity
    obtain ⟨K,k,V⟩ := ih e
    obtain ⟨B,w,G⟩ := step_error j p (half_pos q)
    let U := max L (max K B)
    have a : L ≤ U := le_max_left _ _
    have v : K ≤ U := (le_max_left _ _).trans (le_max_right _ _)
    have d : B ≤ U := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨U,b.trans a,?_⟩
    intro c n o h g
    have u := compare_error (c:=model n c) (F o (weaker h a) g).2
      (V o (weaker h v) g) y (min_le_left _ _)
    have m := G o (weaker h d) g
    rw [show critical (j+1) (model n c) = quad (model n c) (critical j (model n c)) from rfl]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (quad (model n c) (sample n j c)) _).trans (by
      linarith only [m,u,(le_div_iff₀' (by positivity : 0 < 2*(T*A)+1)).mp
        (show η ≤ ε/2/(2*(T*A)+1) from min_le_right _ _)])

end Powers

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
