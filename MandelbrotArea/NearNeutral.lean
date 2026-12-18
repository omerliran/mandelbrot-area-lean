module

public import MandelbrotArea.MultiplierProjection
public import MandelbrotArea.DiskZero
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Local persistence even at a multiple root

Every multiplier sufficiently close to a specified neutral one
occurs for some parameter in any prescribed neighborhood. No
assumption on the least period or the critical orbit is needed.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.NeutralCycle
noncomputable section

variable {c p z b : ℂ} {m n q : ℕ} {r : ℝ}

public theorem persist {F : ℂ → ℂ → ℂ}
    (jnt : Continuous (fun x : ℂ × ℂ ↦ F x.1 x.2))
    (an : ∀ w, Differentiable ℂ (F w))
    (iso : ∀ᶠ z in 𝓝[≠] c, F b z ≠ 0) (e : F b c = 0)
    {S : Set ℂ} (hs : S ∈ 𝓝 c) :
    ∀ᶠ w in 𝓝 b, ∃ z ∈ S, F w z = 0 := by
  obtain ⟨δ,d,u⟩ := mem_nhdsWithin_iff.mp iso
  obtain ⟨ε,pos,t⟩ := nhds_basis_closedBall.mem_iff.mp hs
  let R := min (δ/2) ε
  have l : 0 < R := lt_min (by linarith) pos
  let W := {x : ℂ × ℂ | ‖F x.1 x.2 - F b x.2‖ < ‖F b x.2‖}
  have v : Continuous (fun x : ℂ × ℂ ↦ F b x.2) :=
    jnt.comp (continuous_const.prodMk continuous_snd)
  have o : IsOpen W := isOpen_lt (jnt.sub v).norm v.norm
  have m : {b} ×ˢ sphere c R ⊆ W := by
    rintro ⟨w,z⟩ ⟨hw,hz⟩
    change w = b at hw
    subst w
    change ‖F b z - F b z‖ < ‖F b z‖
    rw [sub_self,norm_zero,norm_pos_iff]
    have j := mem_sphere.mp hz
    exact u ⟨mem_ball.mpr (j.trans_lt ((min_le_left _ _).trans_lt (by linarith))),
      show z ≠ c from dist_pos.mp (j.symm ▸ l)⟩
  obtain ⟨A,B,r,_,s,v',g⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere c R) o m
  filter_upwards [r.mem_nhds (s (mem_singleton b))] with w hw
  obtain ⟨z,hz,k⟩ := Return.zero_of_comparison l (an w) (an b)
    (mem_closedBall_self l.le) e (fun x hx ↦ g (show (w,x) ∈ A ×ˢ B from ⟨hw,v' hx⟩))
  exact ⟨z,t (closedBall_subset_closedBall (min_le_right _ _) hz),k⟩

public theorem projection (h : 0 < q) (a : ‖b‖ = 1) (e : equation q b c = 0)
    {S : Set ℂ} (hs : S ∈ 𝓝 c) :
    ∀ᶠ w in 𝓝 b, ∃ z ∈ S, ∃ p, (orbit z p q).1 = p ∧ (orbit z p q).2 = w := by
  have ev := persist (F := equation q) (joint q)
    (fun w z ↦ (entire q w z).differentiableAt) (isolated h a c) e hs
  filter_upwards [ev] with w hw
  obtain ⟨z,hz,t⟩ := hw
  exact ⟨z,hz,(equation_iff h).mp t⟩

public theorem nearby (h : 0 < q) (a : c ∈ level q 1) {S : Set ℂ} (hs : S ∈ 𝓝 c)
    (r : ℝ) (l : r < 1) (m : ℕ) :
    ∃ z ∈ S, ∃ p, (orbit z p q).1 = p ∧ ‖(orbit z p q).2‖ < 1 ∧
      r < ‖(orbit z p q).2‖^m := by
  obtain ⟨p,hp,v⟩ := a
  let b := (orbit c p q).2
  have w : b ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right]
    exact v.le
  have e := projection h v ((equation_iff h).mpr ⟨p,hp,rfl⟩) hs
  have d : ∀ᶠ t in 𝓝 b, r < ‖t‖ ^ m :=
    (continuousAt_id.norm.pow m).eventually (lt_mem_nhds (show r < ‖b‖^m by
      rw [show ‖b‖ = 1 from v,one_pow]; exact l))
  obtain ⟨t,⟨⟨z,hz,x,j,f⟩,t1⟩,t2⟩ := mem_closure_iff_nhds.mp w _ (e.and d)
  rw [mem_ball,dist_zero_right] at t2
  exact ⟨z,hz,x,j,by rwa [f],by rwa [f]⟩

end
end MandelbrotArea.Periods.NeutralCycle
