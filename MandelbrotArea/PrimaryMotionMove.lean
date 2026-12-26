module

public import MandelbrotArea.PrimaryMotionBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A local motion of a marked point

A half turn around the moving midpoint carries the initial point to
the point on the path. Compactness gives a common radial cutoff for
all these turns. Precomposing by the inverse of the first turn makes
the motion start at the identity.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {α : I → ℂ}

private def turn (x : ℂ) (θ : ℝ → ℝ) (w : ℂ) : ℂ :=
  x + Complex.exp ((θ (dist w x) : ℂ) * Complex.I) * (w - x)

private lemma turn_inverse (x : ℂ) (θ : ℝ → ℝ) (w : ℂ) :
    turn x (-θ) (turn x θ w) = w := by
  have e : dist (turn x θ w) x = dist w x := by
    rw [turn,dist_eq_norm,add_sub_cancel_left,norm_mul,
      Complex.norm_exp_ofReal_mul_I,one_mul,dist_eq_norm]
  rw [turn,e,turn,add_sub_cancel_left,← mul_assoc,Pi.neg_apply,
    Complex.ofReal_neg,neg_mul,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,
    one_mul,add_sub_cancel]

private def turnAround (x : ℂ) (θ : ℝ → ℝ) (h : Continuous θ) : ℂ ≃ₜ ℂ where
  toFun := turn x θ
  invFun := turn x (-θ)
  left_inv := turn_inverse x θ
  right_inv w := by simpa only [neg_neg] using turn_inverse x (-θ) w
  continuous_toFun := by unfold turn; fun_prop
  continuous_invFun := by unfold turn; fun_prop

private lemma turns_move (q : Continuous α) {θ : ℝ → ℝ} (h : Continuous θ) :
    Motion (fun t ↦ turnAround (α t) θ h) := by
  constructor
  · change Continuous (fun z : I × ℂ ↦ turn (α z.1) θ z.2)
    unfold turn
    fun_prop
  change Continuous (fun z : I × ℂ ↦ turn (α z.1) (-θ) z.2)
  unfold turn
  fun_prop

/-- A path staying inside the open ball of radius r at its starting
point extends to a motion supported in the corresponding closed ball. -/
public theorem one_motion (p : 0 < r) (q : Continuous α) (e : ∀ t, dist (α t) (α 0) < r) :
    ∃ B : I → ℂ ≃ₜ ℂ, Motion B ∧ B 0 = Homeomorph.refl ℂ ∧
      (∀ t, B t (α 0) = α t) ∧ ∀ t, ∀ z ∉ closedBall (α 0) r, B t z = z := by
  obtain ⟨u,_,mx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (q.dist (continuous_const (y := α 0))).continuousOn
  let s := max (r/2) (dist (α u) (α 0))
  have sr : s < r := max_lt (half_lt_self p) (e u)
  let x (t : I) := (α 0 + α t) / 2
  have cx : Continuous x := by unfold x; fun_prop
  have near (t : I) : dist (α 0) (x t) ≤ s/2 := by
    rw [dist_eq_norm,show α 0 - x t = (α 0 - α t)/2 by unfold x; ring,
      norm_div,Complex.norm_ofNat,← dist_eq_norm,dist_comm]
    exact div_le_div_of_nonneg_right ((mx (mem_univ t)).trans (le_max_right _ _)) (by norm_num)
  let θ := fun d : ℝ ↦ π * min 1 (max 0 (r - 2*d) / (r-s))
  have ct : Continuous θ := by unfold θ; fun_prop
  let F (t : I) := turnAround (x t) θ ct
  have move : Motion F := turns_move cx ct
  have carry (t : I) : F t (α 0) = α t := by
    have at_start : θ (dist (α 0) (x t)) = π := by
      have le : r-s ≤ max 0 (r - 2 * dist (α 0) (x t)) :=
        le_max_of_le_right (by linarith only [near t])
      unfold θ
      rw [min_eq_left ((one_le_div (sub_pos.mpr sr)).mpr le),mul_one]
    change turn (x t) θ (α 0) = α t
    rw [turn,at_start,Complex.exp_pi_mul_I]
    unfold x
    ring
  have fix (t : I) (z : ℂ) (h : z ∉ closedBall (α 0) r) : F t z = z := by
    have out := not_le.mp (mt mem_closedBall.mpr h)
    have nonpos : r - 2 * dist z (x t) ≤ 0 := by
      linarith only [out,dist_triangle_right z (α 0) (x t),near t,sr]
    have at_z : θ (dist z (x t)) = 0 := by simp [θ,max_eq_left nonpos]
    change turn (x t) θ z = z
    simp [turn,at_z]
  refine ⟨fun t ↦ (F 0).symm.trans (F t),⟨?_,?_⟩,?_,?_,?_⟩
  · exact move.direct.comp
      (continuous_fst.prodMk ((F 0).symm.continuous.comp continuous_snd))
  · exact (F 0).continuous.comp move.back
  · ext w
    exact (F 0).apply_symm_apply w
  · intro t
    rw [Homeomorph.trans_apply,(F 0).symm_apply_eq.mpr (carry 0).symm,carry]
  intro t z h
  rw [Homeomorph.trans_apply,(F 0).symm_apply_eq.mpr (fix 0 z h).symm,fix t z h]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
