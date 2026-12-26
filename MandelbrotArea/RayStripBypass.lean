module

public import MandelbrotArea.RayStripBasic
import MandelbrotArea.PrimaryMotionZero
import MandelbrotArea.WindowTransferLiftPaths

/-!
# Lifting all bypasses through one pushed quadratic

The radicand can vanish only at radius zero. At that radius it is
constant, so the family lifts continuously with the prescribed starts
and its zero-radius path is again constant.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {x : ℂ} {L ε : ℝ} {P : ℂ ≃ₜ ℂ} {α a₁ : C(ℝ,ℂ)}
  {C₀ C₁ : ℝ × ℝ → ℂ} {B₀ : C(Icc (0:ℝ) ε, C(I,ℂ))}

public theorem Bypass.lift (v : Bypass (labels m x) α C₀ ε B₀)
    (h : RayChart (labels m x) a₁ L C₁)
    (w : Cycles m x P) (p : 0 < m) (q : ε < L)
    (e : ∀ y ∈ insert (0,0) (band L), (P ∘ quad x) (C₁ y) = C₀ y) :
    ∃ B₁ : C(Icc (0:ℝ) ε, C(I,ℂ)), (∀ r, B₁ r 0 = C₁ (r.val,-r.val)) ∧
      (∀ r t, (P ∘ quad x) (B₁ r t) = B₀ r t) ∧
      ∀ r, r.val = 0 → ∀ t, B₁ r t = a₁ 0 := by
  have side (r : Icc (0:ℝ) ε) : (r.val,-r.val) ∈ insert (0,0) (band L) := by
    rcases r.property.1.eq_or_lt with z | u
    · rw [← z,neg_zero]
      exact mem_insert _ _
    have b := r.property.2.trans_lt q
    exact Or.inr ⟨⟨u,b⟩,neg_lt_neg b,(neg_neg_of_pos u).trans h.pos⟩
  let g : C(Icc (0:ℝ) ε,ℂ) := ⟨fun r => C₁ (r.val,-r.val),h.cont.comp_continuous
    (continuous_subtype_val.prodMk continuous_subtype_val.neg) side⟩
  let F (z : I × Icc (0:ℝ) ε) := P.symm (B₀ z.2 z.1) - x
  have c : Continuous F :=
    (P.symm.continuous.comp (B₀.uncurry.continuous.comp continuous_swap)).sub continuous_const
  have base (r : Icc (0:ℝ) ε) : F (0,r) = g r ^ 2 := by
    change P.symm (B₀ r 0) - x = C₁ (r.val,-r.val) ^ 2
    rw [v.left,← e _ (side r),comp_apply,P.symm_apply_apply,quad,add_sub_cancel_right]
  have critical : P x ∈ labels m x := by
    have k := w.cycle 0 (Nat.zero_le m)
    rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ p)] at k
    exact ⟨1,p,by simpa [quad] using k.symm⟩
  have fixed (z : I × Icc (0:ℝ) ε) : F z = 0 ↔ g z.2 = 0 := by
    obtain ⟨t,r⟩ := z
    have eq : F (t,r) = 0 ↔ F (0,r) = 0 := by
      unfold F
      rcases r.property.1.eq_or_lt with a | a
      · rw [v.zero r a.symm t,v.zero r a.symm 0]
      have ne (s : I) : B₀ r s ≠ P x := fun d => (v.free r a s).1 (d.symm ▸ critical)
      rw [sub_eq_zero,sub_eq_zero,P.symm_apply_eq,P.symm_apply_eq]
      exact iff_of_false (ne t) (ne 0)
    rw [eq,base]
    simp
  obtain ⟨H,cH,sq,start⟩ := lift_fixed_zeros F c g base fixed
  let B : C(Icc (0:ℝ) ε × I,ℂ) := ⟨H ∘ Prod.swap,cH.comp continuous_swap⟩
  refine ⟨B.curry,start,?_,?_⟩
  · intro r t
    change P (H (t,r)^2 + x) = B₀ r t
    rw [sq]
    unfold F
    rw [sub_add_cancel,P.apply_symm_apply]
  intro r z t
  have at_zero : B.curry r 0 = a₁ 0 := by
    change H (0,r) = a₁ 0
    rw [start]
    change C₁ (r.val,-r.val) = a₁ 0
    rw [z,neg_zero,h.start]
  have same (u : I) : B.curry r u ^ 2 = a₁ 0 ^ 2 := by
    rw [← at_zero]
    change H (u,r) ^ 2 = H (0,r) ^ 2
    rw [sq,sq]
    unfold F
    rw [v.zero r z u,v.zero r z 0]
  by_cases a : a₁ 0 = 0
  · simpa [a] using same t
  have ne (u : I) : B.curry r u ≠ 0 :=
    fun y => pow_ne_zero 2 a ((same u).symm.trans (by simp [y]))
  exact (Carry.square_constant (B.curry r).continuous ne
    (fun u s => (same u).trans (same s).symm) t 0).trans at_zero

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
