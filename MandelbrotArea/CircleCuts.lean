module

public import MandelbrotArea.JuliaTopology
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Separating compact sets by functions with simple zero sets

The elementary functions are cones on disks. Taking the maximum
of finitely many cones keeps the zero set in a finite union of
circles. The next separator can always use smaller radii.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

public lemma normalized_pair (z y : ℂ) (a : ‖z‖ = ‖y‖) (b : ‖z-1‖ = ‖y-1‖) :
    z = y ∨ z = (starRingEnd ℂ) y := by
  have u := congrArg (fun x : ℝ ↦ x^2) a
  have v := congrArg (fun x : ℝ ↦ x^2) b
  simp only [Complex.sq_norm,Complex.normSq_sub,map_one,mul_one] at u v
  have l : z.re = y.re := by linarith
  rw [Complex.normSq_apply,Complex.normSq_apply,l,add_right_inj,
    ← pow_two,← pow_two,sq_eq_sq_iff_eq_or_eq_neg] at u
  exact u.imp (Complex.ext l) fun d ↦ Complex.ext l (by simpa using d)

public lemma circles (p : r ≠ s) (x y : ℂ) : (sphere x r ∩ sphere y s).Finite := by
  by_cases b : (sphere x r ∩ sphere y s).Nonempty
  · obtain ⟨z,h,j⟩ := b
    have t : y-x ≠ 0 := sub_ne_zero.mpr fun e ↦ p ((mem_sphere.mp h).symm.trans
      (by rw [← e]; exact mem_sphere.mp j))
    let w (u : ℂ) := (u-x)/(y-x)
    have a (u : ℂ) : ‖w u‖ = dist u x / ‖y-x‖ := by unfold w; rw [norm_div,dist_eq_norm]
    have d (u : ℂ) : ‖w u-1‖ = dist u y / ‖y-x‖ := by
      unfold w
      rw [div_sub_one t,sub_sub_sub_cancel_right,norm_div,dist_eq_norm]
    have f : Injective w := fun _ _ h ↦ sub_left_inj.mp ((div_left_inj' t).mp h)
    refine (((finite_singleton (w z)).insert ((starRingEnd ℂ) (w z))).preimage
      f.injOn).subset ?_
    rintro v ⟨m,n⟩
    exact (normalized_pair (w v) (w z)
      (by rw [a,a,mem_sphere.mp m,mem_sphere.mp h])
      (by rw [d,d,mem_sphere.mp n,mem_sphere.mp j])).symm
  rw [not_nonempty_iff_eq_empty.mp b]
  exact finite_empty

@[expose] public def Thin (K : Set ℂ) :=
  ∃ a : ℝ, 0 < a ∧ ∀ r : ℝ, 0 < r → r < a → ∀ x, (sphere x r ∩ K).Finite

public lemma empty_thin : Thin ∅ := ⟨1,one_pos,fun _ _ _ _ ↦ by simp⟩

public lemma Thin.combine (h : Thin K) (k : Thin U) (m : V ⊆ K ∪ U) : Thin V := by
  obtain ⟨r,p,g⟩ := h
  obtain ⟨s,v,d⟩ := k
  refine ⟨min r s,lt_min p v,fun u b a x ↦ ?_⟩
  have l := (g u b (lt_min_iff.mp a).1 x).union (d u b (lt_min_iff.mp a).2 x)
  rw [← inter_union_distrib_left] at l
  exact l.subset (inter_subset_inter_right _ m)

public theorem cones (k : IsCompact K) (v : IsClosed V)
    (o : Disjoint K V) (l : Thin U) :
    ∃ F : ℂ → ℝ, Continuous F ∧ (∀ x ∈ K, 0 < F x) ∧ (∀ x ∈ V, F x < 0) ∧
      Thin {x | F x = 0} ∧ ({x | F x = 0} ∩ U).Finite := by
  refine k.induction_on (p:=fun S ↦ ∃ F : ℂ → ℝ, Continuous F ∧ (∀ x ∈ S, 0 < F x) ∧
    (∀ x ∈ V, F x < 0) ∧ Thin {x | F x = 0} ∧ ({x | F x = 0} ∩ U).Finite)
    ?_ ?_ ?_ ?_
  · exact ⟨fun _ ↦ -1,continuous_const,by simp,by simp,by simpa using empty_thin,by simp⟩
  · rintro A B t ⟨F,c,h,m,w,f⟩
    exact ⟨F,c,fun x hx ↦ h x (t hx),m,w,f⟩
  · rintro A B ⟨F,c,h,m,w,f⟩ ⟨G,d,j,n,u,g⟩
    have a : {x | max (F x) (G x) = 0} ⊆ {x | F x = 0} ∪ {x | G x = 0} := by
      intro x hx
      rcases le_total (F x) (G x) with r|r
      · exact Or.inr ((max_eq_right r).symm.trans hx)
      · exact Or.inl ((max_eq_left r).symm.trans hx)
    refine ⟨fun x ↦ max (F x) (G x),c.max d,?_,fun x hx ↦ max_lt (m x hx) (n x hx),
      w.combine u a,?_⟩
    · rintro x (hx|hx)
      · exact (h x hx).trans_le (le_max_left _ _)
      · exact (j x hx).trans_le (le_max_right _ _)
    · have z := f.union g
      rw [← union_inter_distrib_right] at z
      exact z.subset (inter_subset_inter_left _ a)
  · intro x hx
    obtain ⟨a,p,q⟩ := l
    obtain ⟨b,t,m⟩ := Metric.isOpen_iff.mp v.isOpen_compl x (disjoint_left.mp o hx)
    let r := min a b / 2
    have d : 0 < r := by unfold r; positivity
    have i := lt_min_iff.mp (half_lt_self (lt_min p t))
    refine ⟨ball x r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ d),
      fun z ↦ r-dist z x,continuous_const.sub (continuous_id.dist continuous_const),
      fun z hz ↦ sub_pos.mpr (mem_ball.mp hz),?_,?_,?_⟩
    · exact fun z hz ↦ sub_neg.mpr (i.2.trans_le
        (le_of_not_gt fun g ↦ m (mem_ball.mpr g) hz))
    · refine ⟨r,d,fun s _ e y ↦ (circles e.ne y x).subset ?_⟩
      exact fun z hz ↦ ⟨hz.1,mem_sphere.mpr (sub_eq_zero.mp hz.2).symm⟩
    · exact (q r d i.1 x).subset fun z hz ↦
        ⟨mem_sphere.mpr (sub_eq_zero.mp hz.1).symm,hz.2⟩

end
end MandelbrotArea.Periods.Renorm.Julia
