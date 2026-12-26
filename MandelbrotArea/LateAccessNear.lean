module

public import MandelbrotArea.LateAccessCross

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local constancy for joined prefixes at a meeting
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}
 {u₀ t₀ j₀ i₀ : ℕ}  {a₁ a₂ : C(ℝ,ℂ)} {β : ℕ → C(ℝ,ℂ)} {s₁ s₂ t₁ t₂ : ℝ}

public theorem cross_zero (a b : C(ℝ,ℂ)) (z : ℝ × ℝ) : cross a b z 0 = a 0 := by
  rw [cross_left a b z (by norm_num : 3*(0:I).val ≤ 1)]
  simp

public theorem cross_one (a b : C(ℝ,ℂ)) (z : ℝ × ℝ) : cross a b z 1 = b 0 := by
  rw [cross_right a b z (by norm_num : 2 ≤ 3*(1:I).val)]
  norm_num

private theorem bridge_safe (l : IsClosed M) {z : ℝ × ℝ}
    (e : a₁ z.1 = a₂ z.2) (d : a₁ z.1 ∉ M) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 z, ∀ t : I,
      a₁ w.1 + ((3*t.val-1:ℝ):ℂ)*(a₂ w.2 - a₁ w.1) ∉ M := by
  let B (w : (ℝ × ℝ) × I) := a₁ w.1.1 + ((3*w.2.val-1:ℝ):ℂ)*(a₂ w.1.2 - a₁ w.1.1)
  have h : Continuous B := by unfold B; fun_prop
  have s : ∀ᶠ w in 𝓝 z, ∀ t ∈ (univ : Set I), B (w,t) ∉ M := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    have m : B (z,t) ∈ Mᶜ := by simpa only [B,← e,sub_self,mul_zero,add_zero,mem_compl_iff] using d
    exact h.continuousAt.eventually (l.isOpen_compl.eventually_mem m)
  exact s.mono fun w y t => y t (mem_univ _)

/-- Meeting prefixes give a locally constant marked class even for
nonisolated crossings. Connect the two moving tips by a short segment
for the intermediate parameter values. -/
public theorem cross_near (l : IsClosed M) (v : FromMark M a₁) (w : FromMark M a₂)
    {z : ℝ × ℝ} (e : a₁ z.1 = a₂ z.2) (p : 0 < z.1) (q : 0 < z.2) :
    ∀ᶠ y in 𝓝 z, Same M (cross a₁ a₂ z) (cross a₁ a₂ y) := by
  let D := freePaths M (a₁ 0) (a₂ 0)
  have u : ∀ᶠ y in 𝓝 z, cross a₁ a₂ y ∈ D := by
    filter_upwards [bridge_safe l e (v.avoid _ p),
      continuous_fst.continuousAt.eventually (eventually_gt_nhds p),
      continuous_snd.continuousAt.eventually (eventually_gt_nhds q)] with y g i j
    refine ⟨cross_zero _ _ _,cross_one _ _ _,?_⟩
    intro t a b
    rcases le_total (3*t.val) 1 with r|r
    · rw [cross_left _ _ _ r]
      have d := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr a)
      exact v.avoid _ (mul_pos (mul_pos (by norm_num) d) i)
    rcases le_total 2 (3*t.val) with k|k
    · rw [cross_right _ _ _ k]
      have d := unitInterval.coe_lt_one.mpr (unitInterval.lt_one_iff_ne_one.mpr b)
      exact w.avoid _ (mul_pos (by linarith only [d]) j)
    rw [cross_middle _ _ _ r k]
    exact g t
  obtain ⟨r,o,a⟩ := Metric.eventually_nhds_iff.mp u
  have m := mem_ball_self (x := z) o
  have k := (convex_ball z r).isPathConnected ⟨z,m⟩
  filter_upwards [ball_mem_nhds z o] with y l
  rw [Same,cross_zero,cross_one]
  exact ((k.joinedIn _ m _ l).map (cross_cont a₁ a₂).continuousOn).mono
    (MapsTo.image_subset (show MapsTo (cross a₁ a₂) (ball z r) D from fun _ s => a s))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
