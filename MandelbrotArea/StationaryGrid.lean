module

public import MandelbrotArea.StationaryPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A finite choice of heights and radii with uniform clearance

The modulus and the imaginary part are both 1-Lipschitz. In a sparse
normalized chart each therefore leaves some level of a fixed grid clear.
The two finite grids depend only on the initial height and outer radius.
-/

open Metric
open scoped Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

private def grid (M : ℕ) (A δ : ℝ) : Finset ℝ :=
  Finset.univ.image fun i : Fin M ↦ A + 10*i.val*δ

/-- If each grid level were approached by a local mark, selecting one
mark at each level would contradict the separation bound. -/
private lemma avoid {M : ℕ} {A K δ : ℝ} {T : Finset ℂ}
    (dp : 0 < δ) (room : 10*(M:ℝ)*δ ≤ A) (W : ℂ → ℂ)
    (sparse : ¬ ∃ t : Fin M → ℂ, (∀ i, t i ∈ T) ∧ (∀ i, ‖W (t i)‖ ≤ K) ∧
      ∀ i j, i ≠ j → δ ≤ dist (W (t i)) (W (t j)))
    (φ : ℂ → ℝ) (lip : ∀ z w, |φ z - φ w| ≤ dist z w) :
    ∃ u ∈ grid M A δ, A ≤ u ∧ u ≤ 2*A ∧
      ∀ z ∈ T, ‖W z‖ ≤ K → 3*δ ≤ |φ (W z) - u| := by
  let level (i : Fin M) := A + 10*i.val*δ
  have one : ∃ i : Fin M, ∀ z ∈ T, ‖W z‖ ≤ K → 3*δ ≤ |φ (W z) - level i| := by
    by_contra! bad
    choose t mem bound close using bad
    refine sparse ⟨t,mem,bound,?_⟩
    have order (i j : Fin M) (a : i < j) : δ ≤ dist (W (t i)) (W (t j)) := by
      have l : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from a)
      have gap : 10*δ ≤ level j - level i := by
        unfold level
        linarith only [mul_le_mul_of_nonneg_right l dp.le]
      have d := (le_abs_self _).trans (lip (W (t j)) (W (t i)))
      rw [dist_comm] at d
      linarith only [gap,d,(abs_lt.mp (close i)).2,(abs_lt.mp (close j)).1,dp]
    intro i j ne
    rcases lt_or_gt_of_ne ne with a|a
    · exact order i j a
    · rw [dist_comm]
      exact order j i a
  obtain ⟨i,free⟩ := one
  refine ⟨level i,Finset.mem_image_of_mem _ (Finset.mem_univ i),?_,?_,free⟩
  · exact le_add_of_nonneg_right (by positivity)
  have l : (i.val:ℝ) < M := by exact_mod_cast i.isLt
  unfold level
  linarith only [room,mul_lt_mul_of_pos_right l dp]

/-- The same normalized chart admits a horizontal access segment and a
circle avoiding the marks. The circle clears even marks outside the search
disk. Choosing both levels in fixed finite sets permits a constant path
on a subsequence. -/
public theorem clearance {η R : ℝ} (a : 0 < η) (b : η ≤ 1) (h : 2 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ U V : Finset ℝ, ∀ p : ℕ, 0 < p →
      ∀ (x : ℕ → ℂ) (r : ℕ → ℝ) (T : Finset ℂ),
        T.card ≤ 2*p → (∀ i < p, 0 < r i) →
        (∀ i < p, ∀ j < p, i ≠ j → r i ≤ dist (x i) (x j)) →
        ∃ k < p, ∃ u ∈ U, ∃ v ∈ V, η ≤ u ∧ u ≤ 2*η ∧ R ≤ v ∧ v ≤ 2*R ∧
          ∀ z ∈ T, δ ≤ |‖(z-x k)/(r k:ℂ)‖ - v| ∧
            (‖(z-x k)/(r k:ℂ)‖ ≤ 2*R+1 → δ ≤ |((z-x k)/(r k:ℂ)).im - u|) := by
  obtain ⟨M,two,pack⟩ := packing a b (show 0 ≤ 2*R+1 by linarith)
  let D := η/(10*(M:ℝ))
  have m : (2:ℝ) ≤ M := by exact_mod_cast two
  have dp : 0 < D := by unfold D; positivity
  have fit : 10*(M:ℝ)*D = η := by unfold D; field_simp
  have small : 3*D ≤ 1 := by
    linarith only [b,fit,dp,mul_le_mul_of_nonneg_right m dp.le]
  refine ⟨3*D,by positivity,grid M η D,grid M R D,?_⟩
  intro p hp x r T size pos sep
  obtain ⟨k,hk,sparse⟩ := pack p hp x r T size pos sep
  let W := fun z : ℂ ↦ (z-x k)/(r k:ℂ)
  obtain ⟨u,hu,lu,uu,access⟩ := avoid dp fit.le W sparse Complex.im (by
    intro z w
    rw [← Complex.sub_im,dist_eq_norm]
    exact Complex.abs_im_le_norm _)
  have room : 10*(M:ℝ)*D ≤ R := by linarith only [fit,b,h]
  obtain ⟨v,hv,lv,uv,circle⟩ := avoid dp room W sparse (fun z ↦ ‖z‖) (by
    intro z w
    rw [dist_eq_norm]
    exact abs_norm_sub_norm_le _ _)
  refine ⟨k,hk,u,hu,v,hv,lu,uu,lv,uv,?_⟩
  intro z hz
  refine ⟨?_,access z hz⟩
  change 3*D ≤ |‖W z‖ - v|
  rcases le_or_gt ‖W z‖ (2*R+1) with localMark|far
  · exact circle z hz localMark
  · exact le_trans (by linarith only [far,uv,small]) (le_abs_self _)

end
end MandelbrotArea.Periods.Stationary
