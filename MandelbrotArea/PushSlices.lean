module

public import MandelbrotArea.PushLast
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Counting visits before escape
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

/-- Every return to the set takes at least τ steps. -/
@[expose] public def Spaced (c : ℂ) (U : Set ℂ) (τ : ℕ) : Prop :=
  ∀ z ∈ U, ∀ i : ℕ, 0 < i → (quad c)^[i] z ∈ U → τ ≤ i

variable {τ : ℕ}

public lemma Spaced.mono (d : Spaced c U τ) (e : V ⊆ U) : Spaced c V τ :=
  fun z h i p t ↦ d z (e h) i p (e t)

public lemma earlier (j : ‖c‖ ≤ 2) (d : m ≤ n) : remain c n ⊆ remain c m := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le d
  rw [add_comm,remain,iterate_add,preimage_comp]
  exact preimage_mono (remain_subset j r)

public lemma Spaced.slice (j : ‖c‖ ≤ 2) (d : Spaced c U τ)
    (a : U ⊆ gone c (n+τ)) (b : U ⊆ remain c n) :
    ∀ z ∈ U, ∀ i : ℕ, 0 < i → (quad c)^[i] z ∉ U := by
  intro z e i l h
  apply (a e).2
  apply earlier j (Nat.add_le_add_left (d z e i l h) n)
  rw [remain,iterate_add,preimage_comp]
  exact b h

public theorem slice_loss (j : ‖c‖ ≤ 2) (s : Sends c H G)
    (u : IntegrableOn H (ball 0 4)) (v : IntegrableOn G (ball 0 4))
    (a : MeasurableSet U) (d : Spaced c U τ) (b : U ⊆ gone c (k * τ)) :
    (∫ z in U, ‖H z‖) ≤ (k:ℝ) * ∫ z in ball (0:ℂ) 4, ‖H z - G z‖ := by
  induction k generalizing U with
  | zero =>
    have h : U = ∅ := eq_empty_of_subset_empty (by simpa [gone,remain] using b)
    simp [h]
  | succ k ih =>
    rw [Nat.succ_mul] at b
    have e : U ⊆ ball 0 4 := b.trans sdiff_subset
    let V := U ∩ remain c (k*τ)
    have p : V ⊆ U := inter_subset_left
    have q : MeasurableSet V := a.inter (remain_measurable c _)
    have l := no_return_mass j s u v q (p.trans e)
      ((d.mono p).slice j (p.trans b) inter_subset_right)
    have r := l.trans (setIntegral_mono_set (u.sub v).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ h ↦ hits_small j (p.trans e) h))
    have w : U \ V ⊆ gone c (k*τ) :=
      fun _ h ↦ ⟨e h.1,fun t ↦ h.2 ⟨h.1,t⟩⟩
    have g := ih (a.diff q) (d.mono sdiff_subset) w
    rw [setIntegral_sdiff q (u.mono_set e).norm p] at g
    push_cast
    linarith only [g,r]

public theorem visit_loss (j : ‖c‖ ≤ 2) (s : Sends c H G)
    (u : IntegrableOn H (ball 0 4)) (v : IntegrableOn G (ball 0 4))
    (a : MeasurableSet U) (d : Spaced c U τ) (b : m ≤ k * τ) :
    (∫ z in U ∩ gone c m, ‖H z‖) ≤ (k:ℝ) * ∫ z in ball (0:ℂ) 4, ‖H z - G z‖ := by
  exact slice_loss j s u v (a.inter (gone_measurable c m)) (d.mono inter_subset_left)
    fun _ h ↦ ⟨h.2.1,fun e ↦ h.2.2 (earlier j b e)⟩

end
end MandelbrotArea.Periods.Pushforward
