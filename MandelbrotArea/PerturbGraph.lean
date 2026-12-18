module

public import MandelbrotArea.PerturbMotion
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The closed graph of the extended motion
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

namespace Atlas
variable (A : Atlas T)

@[expose] public def pairs (e : ℂ) := range (fun i ↦ (A.loc i 0,A.loc i e))
@[expose] public def graph (e : ℂ) := closure (A.pairs e)
@[expose] public def target (e : ℂ) := ⋃ U, A.part e U

public lemma base (i : Label) (e : ℂ) : (A.loc i 0,A.loc i e) ∈ A.graph e :=
  subset_closure (show _ ∈ A.pairs e from ⟨i,rfl⟩)

public lemma compact_graph (l : ‖e‖ < 1) : IsCompact (A.graph e) := by
  apply ((isCompact_closedBall (0:ℂ) 4).prod (isCompact_closedBall (0:ℂ) 4)).closure_of_subset
  rintro _ ⟨i,rfl⟩
  exact ⟨mem_closedBall_zero_iff.mpr (A.loc_size i (by norm_num)),
    mem_closedBall_zero_iff.mpr (A.loc_size i l)⟩

variable {a' b' : ℂ × ℂ}

@[expose] public def scaled (e : ℂ) (a b : ℂ × ℂ) : Prop :=
  (dist a.2 b.2/16) ^ (1+‖e‖) ≤ (dist a.1 b.1/16) ^ (1-‖e‖) ∧
  (dist a.1 b.1/16) ^ (1+‖e‖) ≤ (dist a.2 b.2/16) ^ (1-‖e‖)

public lemma scaled_closed (l : ‖e‖ < 1) (a : ℂ × ℂ) : IsClosed {b | scaled e a b} := by
  unfold scaled
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · exact isClosed_le (((continuous_const.dist continuous_snd).div_const _).rpow_const
      (fun _ ↦ Or.inr (by positivity)))
      (((continuous_const.dist continuous_fst).div_const _).rpow_const
        (fun _ ↦ Or.inr (sub_nonneg.mpr l.le)))
  exact isClosed_le (((continuous_const.dist continuous_fst).div_const _).rpow_const
    (fun _ ↦ Or.inr (by positivity)))
    (((continuous_const.dist continuous_snd).div_const _).rpow_const
      (fun _ ↦ Or.inr (sub_nonneg.mpr l.le)))

public lemma scaled_symm (e : ℂ) (a b : ℂ × ℂ) : scaled e a b ↔ scaled e b a := by
  unfold scaled;rw [dist_comm a.1,dist_comm a.2]

public theorem distortion (l : ‖e‖ < 1) (x : a' ∈ A.graph e) (y : b' ∈ A.graph e) :
    scaled e a' b' := by
  refine closure_minimal ?_ (scaled_closed l a') y
  rintro _ ⟨i,rfl⟩
  apply (scaled_symm _ _ _).mpr
  refine closure_minimal ?_ (scaled_closed l _) x
  rintro _ ⟨j,rfl⟩
  exact A.motion i j l

public lemma inject_first (l : ‖e‖ < 1) : InjOn Prod.fst (A.graph e) := by
  intro a ha b hb eq
  have k := (A.distortion l ha hb).1
  rw [eq,dist_self,zero_div,Real.zero_rpow (sub_pos.mpr l).ne'] at k
  refine Prod.ext eq (Classical.byContradiction fun s ↦ ?_)
  exact k.not_gt (Real.rpow_pos_of_pos (div_pos (dist_pos.mpr s) (by norm_num)) _)

public lemma inject_second (l : ‖e‖ < 1) : InjOn Prod.snd (A.graph e) := by
  intro a ha b hb eq
  have k := (A.distortion l ha hb).2
  rw [eq,dist_self,zero_div,Real.zero_rpow (sub_pos.mpr l).ne'] at k
  refine Prod.ext (Classical.byContradiction fun s ↦ ?_) eq
  exact k.not_gt (Real.rpow_pos_of_pos (div_pos (dist_pos.mpr s) (by norm_num)) _)

end Atlas

end
end MandelbrotArea.Periods.Perturbation
