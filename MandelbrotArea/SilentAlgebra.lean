module

public import MandelbrotArea.CauchyMoments
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Multipliers that preserve vanishing

On a bounded sequence of points, the multipliers that preserve
vanishing of all polynomial moments include the coordinate and
are closed under bounded pointwise convergence.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

variable {f g : ℕ → ℂ}

namespace Silent

public lemma terms_annulus (h : Silent x b) (l : 3 < ‖w‖) :
    Summable fun i ↦ b i/(w-x i) := by
  refine .of_norm_bounded h.finite.norm fun i ↦ ?_
  rw [norm_div]
  exact div_le_self (norm_nonneg _) (by linarith [norm_sub_norm_le w (x i),h.small i])

public lemma sub (h : Silent x f) (k : Silent x g) : Silent x (fun i ↦ f i - g i) := by
  refine ⟨h.small,h.finite.sub k.finite,fun w l u ↦ ?_⟩
  simpa only [transform,sub_div,(h.terms_annulus l).tsum_sub (k.terms_annulus l)]
    using (congrArg₂ (· - ·) (h.annul w l u) (k.annul w l u)).trans (sub_zero _)

public lemma scale (h : Silent x b) (p : ℂ) : Silent x (fun i ↦ b i*p) := by
  refine ⟨h.small,h.finite.mul_right _,fun w l u ↦ ?_⟩
  unfold transform
  simp only [mul_div_right_comm (b _) p,tsum_mul_right]
  exact congrArg (· * p) (h.annul w l u) |>.trans (zero_mul _)

public lemma limit {a : ℕ → ℕ → ℂ} {B : ℕ → ℝ} (s : Summable B)
    (k : ∀ n, Silent x (a n)) (l : ∀ i, Tendsto (fun n ↦ a n i) atTop (𝓝 (b i)))
    (m : ∀ n i, ‖a n i‖ ≤ B i) : Silent x b := by
  refine ⟨(k 0).small,.of_norm_bounded s
    (fun i ↦ le_of_tendsto (l i).norm (Eventually.of_forall (fun n ↦ m n i))),
    fun w v u ↦ ?_⟩
  have d := tendsto_tsum_of_dominated_convergence (f := fun n i ↦ a n i / (w-x i)) s
    (fun i ↦ (l i).div_const (w-x i)) (Eventually.of_forall (fun n i ↦
      show ‖a n i/(w-x i)‖ ≤ B i by
        rw [norm_div]
        exact (div_le_self (norm_nonneg _) (by
          linarith [norm_sub_norm_le w (x i),(k 0).small i])).trans (m n i)))
  exact tendsto_nhds_unique d (tendsto_const_nhds.congr'
    (Eventually.of_forall (fun n ↦ ((k n).annul w v u).symm)))

end Silent

@[expose] public def Good (x f : ℕ → ℂ) :=
  ∀ ⦃b⦄, Silent x b → Silent x (fun i ↦ b i * f i)

namespace Good

public lemma const (x : ℕ → ℂ) (p : ℂ) : Good x (fun _ ↦ p) := fun _ h ↦ h.scale _

public lemma coord (x : ℕ → ℂ) : Good x x := fun _ h ↦ h.shift

public lemma sub (a : Good x f) (e : Good x g) : Good x (fun i ↦ f i-g i) := by
  intro b h
  simpa only [mul_sub] using (a h).sub (e h)

public lemma add (a : Good x f) (e : Good x g) : Good x (fun i ↦ f i+g i) := by
  simpa only [zero_sub,sub_neg_eq_add] using a.sub ((const x 0).sub e)

public lemma mul (a : Good x f) (e : Good x g) : Good x (fun i ↦ f i*g i) := by
  intro b h
  simpa only [mul_assoc] using e (a h)

public lemma pow (a : Good x f) (n : ℕ) : Good x (fun i ↦ f i^n) := by
  induction n with
  | zero => simpa using const x 1
  | succ n ih => simpa only [pow_succ] using ih.mul a

public lemma limit {a : ℕ → ℕ → ℂ} {C : ℝ} (h : ∀ n, Good x (a n))
    (l : ∀ i, Tendsto (fun n ↦ a n i) atTop (𝓝 (f i)))
    (u : ∀ n i, ‖a n i‖ ≤ C) : Good x f := by
  intro b v
  refine Silent.limit (v.finite.norm.mul_right C) (a := fun n i ↦ b i*a n i)
    (fun n ↦ h n v) (fun i ↦ (l i).const_mul _) ?_
  intro n i
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (u n i) (norm_nonneg _)

end Good

end
end MandelbrotArea.Periods.SummableOrbit
