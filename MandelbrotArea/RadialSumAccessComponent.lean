module

public import MandelbrotArea.UniformRate
public import MandelbrotArea.RayMotion
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A periodic access to a repelling point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Access
open Julia Expansion Separation
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h : ℕ}
  {r R t s d ε M₀ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ}

/-- A contracting inverse near a repeller must send some escaping
point back to the same local component in finitely many steps. -/
public theorem connected_access (s : c ∈ M) (P : p ∈ body c)
    (b : p ∉ interior (body c)) (C : Chart c p m R g) :
    ∃ x h U, 0 < h ∧ U ⊆ ball p R \ body c ∧ IsPreconnected U ∧ x ∈ U ∧ g^[h] x ∈ U := by
  obtain ⟨L,T⟩ := uniform_rate
  let r := min R 1
  have q : 0 < r := lt_min C.pos one_pos
  have l : r ≤ R := min_le_left ..
  have a : r ≤ 1 := min_le_right ..
  obtain ⟨x,d,w⟩ : ∃ x ∈ ball p r, x ∉ body c := by
    by_contra! h
    exact b (mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds p q) h))
  let J := Fin (capacity m L + 1)
  let H (i : J) := g^[i.val] x
  have o (i : J) : H i ∈ ball p r := (C.maps l).iterate _ d
  have e (n : ℕ) : g^[n] x ∉ body c := fun u ↦ w ((C.equation l d n) ▸
    (show (quad c)^[m*n] (g^[n] x) ∈ body c from forward u _))
  obtain ⟨B,k⟩ := T c s (range H) (finite_range H) (by rintro _ ⟨i,rfl⟩; exact e _)
  let N := B+1
  let n := 2*N
  have E : 0 < N := Nat.succ_pos _
  let len := B+m*n*L
  have A (i : J) : Chain c len (g^[n] (H i)) 5 :=
    k _ _ (by rw [C.equation l (o i)]; exact mem_range_self _)
  unfold Chain at A
  choose F ini last steps using A
  have Z (i : J) : F i 0 = g^[n+i.val] x := by rw [ini,iterate_add_apply]
  have I (i : J) : F i 0 ∈ ball p r \ body c := by
    rw [Z]
    exact ⟨(C.maps l).iterate _ d,e _⟩
  have D (i : J) : Track c p r N len (F i) := by
    refine ⟨q,P,steps i,?_,?_⟩
    · rw [ini]
      apply (C.depth l (o i) n).trans
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (show N+1 ≤ n by unfold n; omega)) q.le
    rw [last,dist_eq_norm]
    have r₀ : ‖p‖ ≤ 2 := P 0
    have b₀ := norm_sub_norm_le (5:ℂ) p
    norm_num at b₀
    linarith only [b₀,r₀,a]
  have W : ¬Distinct (ball p r \ body c) (fun i ↦ F i 0) := by
    intro h
    have Y : Fintype.card J ≤ capacity m L := by
      refine Separation.budget D Subset.rfl I h E (show 0 < 1+2*m*L by omega) q ?_
      exact le_trans (Nat.add_le_add_right (show B ≤ N by omega) _)
        (le_of_eq (by unfold n; ring))
    rw [show Fintype.card J = _ from Fintype.card_fin _] at Y
    omega
  unfold Distinct at W
  push Not at W
  obtain ⟨i,j,f,U,v,u,Q,V⟩ := W
  have h : U ⊆ ball p R \ body c := v.trans (sdiff_subset_sdiff (ball_subset_ball l) Subset.rfl)
  rw [Z] at Q V
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne f) with t|t
  · refine ⟨_,j.val-i.val,U,by omega,h,u,Q,?_⟩
    rwa [← iterate_add_apply,show j.val-i.val+(n+i.val)=n+j.val by omega]
  refine ⟨_,i.val-j.val,U,by omega,h,u,V,?_⟩
  rwa [← iterate_add_apply,show i.val-j.val+(n+j.val)=n+i.val by omega]

end Access

end
end MandelbrotArea.Periods.Renorm
