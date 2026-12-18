module

public import MandelbrotArea.SurgeryMotion
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# The univalent part of the return remains univalent on every smaller disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Perturb

variable {W D A' : Set ℂ} {q : ℕ}


variable (chart : Charts c n U W φ ψ)
include chart

public lemma separated (l : i < n) (p : z ∈ disk) (b : w ∈ disk) :
    moved c n U ψ i c z ≠ -moved c n U ψ i c w := by
  rw [moved_base,moved_base]
  intro d
  have y : track c n U ψ (i+1) z = track c n U ψ (i+1) w := by
    have s (x : ℂ) : track c n U ψ (i+1) x = (track c n U ψ i x)^2+c :=
      point_step c (tailChart c n U ψ x) i
    rw [s,s,d,neg_sq]
  have e := chart.track_inj l p b y
  subst w
  exact chart.track_nonzero l p (neg_eq_self.mp d.symm)

public lemma paired (l : i < n) (d : s < 1) :
    ∀ᶠ x in 𝓝 c, ∀ z ∈ closedBall (0:ℂ) s, ∀ w ∈ closedBall (0:ℂ) s,
      moved c n U ψ i x z ≠ -moved c n U ψ i x w := by
  let F := moved c n U ψ i
  let K := closedBall (0:ℂ) s
  have j : K ⊆ disk := closedBall_subset_ball d
  have g : ∀ᶠ x in 𝓝 c, ∀ y ∈ K ×ˢ K, F x y.1 ≠ -F x y.2 := by
    apply tube ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    rintro ⟨z,w⟩ ⟨p,b⟩
    let G := fun y : ℂ × ℂ × ℂ ↦ (y.1,y.2.1)
    let H := fun y : ℂ × ℂ × ℂ ↦ (y.1,y.2.2)
    have u : Continuous G := continuous_fst.prodMk continuous_snd.fst
    have v : Continuous H := continuous_fst.prodMk continuous_snd.snd
    have a : ContinuousAt (fun y : ℂ × ℂ × ℂ ↦ F y.1 y.2.1) (c,z,w) :=
      (joint chart i c (j p)).comp_of_eq (f:=G) (u.continuousAt (x:=(c,z,w))) rfl
    have k : ContinuousAt (fun y : ℂ × ℂ × ℂ ↦ F y.1 y.2.2) (c,z,w) :=
      (joint chart i c (j b)).comp_of_eq (f:=H) (v.continuousAt (x:=(c,z,w))) rfl
    have o : F c z - (-F c w) ≠ 0 := sub_ne_zero.mpr (separated chart l (j p) (j b))
    filter_upwards [(a.sub k.neg).eventually_ne o] with y h
    exact sub_ne_zero.mp h
  filter_upwards [g] with x k z p w b using k (z,w) ⟨p,b⟩

public lemma injective (d : s < 1) (l : i ≤ n) :
    ∀ᶠ x in 𝓝 c, InjOn (moved c n U ψ i x) (closedBall 0 s) := by
  induction i with
  | zero =>
    refine Eventually.of_forall fun x z p w b e ↦ ?_
    simp only [moved,point,iterate_zero_apply,add_left_inj] at e
    exact chart.tail_inj (closedBall_subset_ball d p) (closedBall_subset_ball d b) e
  | succ i ih =>
    filter_upwards [ih (by omega),paired chart l d] with x h y z p w b e
    rw [moved_step,moved_step,add_left_inj,sq_eq_sq_iff_eq_or_eq_neg] at e
    exact h p b (e.resolve_right (y z p w b))

end Perturb

end
end MandelbrotArea.Periods.Surgery
