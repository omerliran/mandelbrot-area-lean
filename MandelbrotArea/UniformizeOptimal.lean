module

public import MandelbrotArea.UniformizeSeparation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius

/-!
# An extremal map for a pair of marked points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Extremal
open Renorm Renorm.Recurrence
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {ι : Type} {L : Filter ι} [NeBot L] {F G : ι → ℂ → ℂ}

public lemma start (h : Bornology.IsBounded U) (i : a ∈ U) :
    ∃ f : ℂ → ℂ, Fixed f U a := by
  obtain ⟨R,k⟩ := h.subset_ball a
  have p := pos_of_mem_ball (k i)
  have b : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  refine ⟨fun z ↦ (z-a)/R,fun x _ ↦ (analyticAt_id.fun_sub analyticAt_const).div_const,
    ?_,?_,by simp⟩
  · intro x l
    rw [Renorm.disk,mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_lt_one p]
    simpa only [mem_ball,dist_eq_norm] using k l
  intro x _ y _ e
  exact sub_left_injective ((div_left_inj' b).mp e)

/-- Maximize the separation of two fixed markings by a bounded normal
limit. The maximizing map still maps into the open disk. -/
public theorem optimal (o : IsOpen U) (s : IsPreconnected U)
    (h : Bornology.IsBounded U) (i : a ∈ U) (j : b ∈ U) (p : a ≠ b) :
    ∃ f : ℂ → ℂ, Fixed f U a ∧ ∀ g : ℂ → ℂ, Fixed g U a → ‖g b‖ ≤ ‖f b‖ := by
  let S := {x : ℝ | ∃ g : ℂ → ℂ, Fixed g U a ∧ ‖g b‖ = x}
  obtain ⟨g,d⟩ := start h i
  have m : ‖g b‖ ∈ S := ⟨g,d,rfl⟩
  have k : BddAbove S := by
    refine ⟨1,?_⟩
    rintro _ ⟨v,t,rfl⟩
    exact (mem_ball_zero_iff.mp (t.into j)).le
  obtain ⟨u,_,w,l⟩ := exists_seq_tendsto_sSup (show S.Nonempty from ⟨_,m⟩) k
  choose Y z e using (show ∀ n, ∃ v : ℂ → ℂ, Fixed v U a ∧ ‖v b‖ = u n from l)
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have B (n : ℕ) (x : ℂ) (t : x ∈ U) : ‖Y n x‖ ≤ 1 :=
    (mem_ball_zero_iff.mp ((z n).into t)).le
  obtain ⟨f,r,_,v,_⟩ := Fatou.family L o (fun n ↦ (z n).analytic)
    (fun n x t ↦ (B n x t).trans (by norm_num))
  have a₀ : f a = 0 :=
    tendsto_nhds_unique (v a i) (tendsto_const_nhds.congr' (Eventually.of_forall
      fun n ↦ (z n).center.symm))
  have b₀ : ‖f b‖ = sSup S := tendsto_nhds_unique (v b j).norm
    ((w.mono_left (Ultrafilter.of_le _)).congr' (Eventually.of_forall fun n ↦ (e n).symm))
  have q : f a ≠ f b := by
    intro y
    have r₀ := le_csSup k m
    rw [← b₀,← y,a₀,norm_zero] at r₀
    exact p (d.inj i j (d.center.trans (norm_le_zero_iff.mp r₀).symm))
  refine ⟨f,⟨r,?_,distinct o s z r v i j q,a₀⟩,fun g d ↦ b₀.symm ▸ le_csSup k ⟨g,d,rfl⟩⟩
  rcases r.is_constant_or_isOpen s with ⟨_,t⟩|t
  · exact (q ((t _ i).trans (t _ j).symm)).elim
  have y : f '' U ⊆ closedBall 0 1 := by
    rintro _ ⟨x,l₀,rfl⟩
    exact mem_closedBall_zero_iff.mpr (le_of_tendsto (v x l₀).norm
      (Eventually.of_forall (fun n ↦ B n x l₀)))
  have u₀ := interior_maximal y (t U Subset.rfl o)
  rw [interior_closedBall'] at u₀
  exact image_subset_iff.mp u₀

end Extremal
end
end MandelbrotArea.Periods.Parapuzzle
