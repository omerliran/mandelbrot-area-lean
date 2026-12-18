module

public import MandelbrotArea.RimReturnClusterUnion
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Compact overlap gives strict inclusion on a larger subdisk
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

public lemma Overlap.room (h : Sheet g) (p : r < α) (q : α < 1) (v₀ : ‖v‖ ≤ r) :
    ball (g v) ((α-r)*(1-r)*‖deriv g 0‖/32) ⊆ g '' closedBall 0 α := by
  let d := α-r
  have z : 0 < d := sub_pos.mpr p
  let F := fun w : ℂ ↦ v+(d:ℂ)*w
  have a : MapsTo F disk (ball 0 α) := by
    intro w m
    apply mem_ball_zero_iff.mpr
    apply (norm_add_le _ _).trans_lt
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg z.le]
    linarith only [v₀,mul_lt_of_lt_one_right z (mem_ball_zero_iff.mp m),
      show d = α-r from rfl]
  have B : MapsTo F disk disk := a.mono_right (ball_subset_ball q.le)
  have C : AnalyticOnNhd ℂ F disk :=
    fun _ _ ↦ analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have K : InjOn F disk :=
    fun _ _ _ _ t ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr z.ne') (add_left_cancel t)
  have L : AnalyticOnNhd ℂ (g ∘ F) disk := fun _ t ↦ (h.ana _ (B t)).comp (C _ t)
  have k := koebe_quarter L (h.inj.comp K B)
  rw [deriv_comp _ (h.ana _ (B origin)).differentiableAt (C _ origin).differentiableAt,
    norm_mul,comp_apply,show deriv F 0 = (d:ℂ) by
      simpa only [mul_one] using (((hasDerivAt_id' (0:ℂ)).const_mul (d:ℂ)).const_add v).deriv,
    show F 0 = v by simp [F],Complex.norm_real,Real.norm_of_nonneg z.le] at k
  apply Subset.trans (ball_subset_ball ?_) (k.trans ?_)
  · change d * (1-r) * ‖deriv g 0‖ / 32 ≤ _
    linarith only [mul_le_mul_of_nonneg_left (compact h (p.trans q) v₀).1 z.le]
  rintro _ ⟨w,t,rfl⟩
  exact ⟨F w,ball_subset_closedBall (a t),rfl⟩

public theorem Missing.inside (a : Missing c) (p : r < α) (q : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R i j f g F G}, 0 < R → R < δ → i < j →
      Chart c R i f g → R ≤ ‖deriv f 0‖ → Chart c R j F G →
      (∀ k < j, R ≤ ‖(quad c)^[k] (G 0)‖) →
      (g '' closedBall 0 r ∩ G '' closedBall 0 α).Nonempty →
        G '' closedBall 0 α ⊆ g '' closedBall 0 α := by
  let ε := (α-r)*(1-r)*(1-α)^2/64
  have A := sub_pos.mpr p
  have B := sub_pos.mpr (p.trans q)
  have C := sub_pos.mpr q
  obtain ⟨δ,b,h⟩ := a.overlap q (show 0 < ε by unfold ε; positivity)
  refine ⟨δ,b,?_⟩
  rintro R i j f g F G o d l k E H t ⟨_,⟨v,v₀,rfl⟩,⟨w,w₀,m⟩⟩ _ ⟨x,X,rfl⟩
  have W := mem_closedBall_zero_iff.mp w₀
  have V := mem_closedBall_zero_iff.mp v₀
  have y := h o d l k E H t (V.trans p.le) W m.symm
  apply Overlap.room k.source p q V
  rw [mem_ball,← m]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (1-α))
  unfold ε at y
  linarith only [y,small_move H.source q W,small_move H.source q (mem_closedBall_zero_iff.mp X),
    mul_le_mul_of_nonneg_left (dist_triangle_right (G x) (G w) (G 0)) (sq_nonneg (1-α))]

/-- For any finite selection of guarded inverse charts, a connected set
covered by their compact subdisks fits in the first slightly enlarged
subdisk it meets. -/
public theorem Missing.union (a : Missing c) (p : r < α) (q : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R i U} {I : Finset ℕ} {f g : ℕ → ℂ → ℂ}, 0 < R → R < δ →
      (∀ j ∈ I, Chart c R j (f j) (g j) ∧ R ≤ ‖deriv (f j) 0‖ ∧
        ∀ k < j, R ≤ ‖(quad c)^[k] (g j 0)‖) →
      IsPreconnected U → U ⊆ ⋃ j ∈ I, g j '' closedBall 0 r →
      i ∈ I → (∀ j ∈ I, i ≤ j) → (U ∩ g i '' closedBall 0 r).Nonempty →
        U ⊆ g i '' closedBall 0 α := by
  obtain ⟨δ,d,h⟩ := a.inside p q
  refine ⟨δ,d,?_⟩
  intro R i U I f g o z w t H k l e
  have b (j) (m : j ∈ I) : ContinuousOn (g j) (closedBall 0 r) :=
    (w j m).1.source.ana.continuousOn.mono (closedBall_subset_ball (p.trans q))
  exact Overlap.union (d:=id) (C:=fun j ↦ g j '' closedBall 0 α)
    (fun j m ↦ ((isCompact_closedBall (0:ℂ) r).image_of_continuousOn (b j m)).isClosed)
    (fun j m ↦ (convex_closedBall _ _).isPreconnected.image _ (b j m))
    (fun _ _ ↦ image_mono (closedBall_subset_closedBall p.le))
    (fun _ v _ w₀ e₁ H ↦ h o z (H.lt_of_ne e₁) (w _ v).1 (w _ v).2.1 (w _ w₀).1 (w _ w₀).2.2)
    t H k l e

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
