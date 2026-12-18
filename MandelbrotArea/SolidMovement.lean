module

public import MandelbrotArea.SolidExterior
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Moving one omitted point

A map with bounded range fixing a compact set can be deformed so
as to omit one more point, while preserving a finite list of earlier
omissions. We move the omitted value locally with a cutoff translation.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}

@[expose] public def Avoid (S A : Set ℂ) :=
  ∃ g : ℂ → ℂ, Continuous g ∧ (∀ x ∈ S, g x = x) ∧ (∀ x, g x ∉ A) ∧
    ∃ K, IsCompact K ∧ ∀ x, g x ∈ K

public lemma cutoff (x : ℂ) (p : 0 < r) (R : ℝ) :
    ∃ f : ℂ → ℝ, Continuous f ∧ (∀ z, ‖f z‖ ≤ 1) ∧
      (∀ z, dist z x ≤ R → f z = 1) ∧ (∀ z, R+r ≤ dist z x → f z = 0) := by
  let f := fun z ↦ max 0 (min 1 ((R+r-dist z x)/r))
  refine ⟨f,continuous_const.max (continuous_const.min ((continuous_const.sub
    (continuous_id.dist continuous_const)).div_const r)),fun z ↦ ?_,fun z q ↦ ?_,fun z q ↦ ?_⟩
  · rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f z from le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · have a : 1 ≤ (R+r-dist z x)/r := (le_div_iff₀ p).mpr (by linarith)
    simp only [f,min_eq_left a,max_eq_right zero_le_one]
  · exact max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr q) p.le))

public lemma empty_avoid (k : IsCompact S) : Avoid S ∅ := by
  obtain ⟨R,t⟩ := k.isBounded.subset_ball 0
  obtain ⟨f,h,_,u,v⟩ := cutoff 0 zero_lt_one R
  let g : ℂ → ℂ := fun z ↦ f z • z
  have o : Continuous g := h.smul continuous_id
  refine ⟨g,o,fun z a ↦ ?_,fun z m ↦ m.elim,_,((isCompact_closedBall 0 (R+1)).image o).insert 0,
    fun z ↦ ?_⟩
  · rw [show g z = f z • z from rfl,u _ (mem_ball.mp (t a)).le,one_smul]
  · rcases le_total (dist z 0) (R+1) with b|b
    · exact .inr ⟨z,b,rfl⟩
    · exact .inl (by simp [g,v z b])

public lemma move (s : Avoid S (insert a A)) (p : 0 < r) (u : ball x (7*r) ⊆ (S ∪ A)ᶜ)
    (t : a ∈ ball x r) (v : b ∈ ball x r) : Avoid S (insert b A) := by
  obtain ⟨g,o,i,j,K,k,m⟩ := s
  obtain ⟨f,h,l,y,z⟩ := cutoff x p (3*r)
  let H := fun w ↦ w + f w • (b-a)
  have d : Continuous H := continuous_id.add (h.smul continuous_const)
  have q : ‖b-a‖ < 2*r := by
    rw [← dist_eq_norm]
    linarith [dist_triangle b x a,mem_ball.mp v,dist_comm x a,mem_ball.mp t]
  have e (w) : dist (H w) w < 2*r := by
    rw [dist_eq_norm,show H w-w = f w • (b-a) by simp [H],norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (l _)).trans_lt q
  have n (w) (b : 4*r ≤ dist w x) : H w = w := by
    simp [H,z w (by linarith)]
  refine ⟨H ∘ g,d.comp o,fun w l ↦ ?_,fun w s ↦ ?_,_,k.image d,
    fun w ↦ mem_image_of_mem _ (m w)⟩
  · rw [comp_apply,i w l]
    exact n w (le_of_not_gt (fun t ↦ u (mem_ball.mpr (by linarith)) (.inl l)))
  · rw [comp_apply] at s
    rcases s with L|L
    · have Q : dist (g w) x ≤ 3*r := by
        linarith [dist_triangle (g w) (H (g w)) x,dist_comm (g w) (H (g w)),
          e (g w),show dist (H (g w)) x < r by rw [L]; exact v]
      simp only [H,y _ Q,one_smul] at L
      exact j w (.inl (by linear_combination L))
    · rcases le_total (4*r) (dist (g w) x) with J|J
      · rw [n _ J] at L
        exact j w (.inr L)
      exact u (mem_ball.mpr (by linarith [e (g w),dist_triangle (H (g w)) (g w) x])) (.inr L)

end
end MandelbrotArea.Periods.Renorm.Envelope
