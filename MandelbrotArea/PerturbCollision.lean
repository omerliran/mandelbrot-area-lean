module

public import MandelbrotArea.PerturbPost
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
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
# Collisions along the critical orbit are independent of the deformation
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

variable {b₁ b₂ : ℂ × ℂ}

public lemma scaled_pair_closed (l : ‖e‖ < 1) :
    IsClosed {p : (ℂ × ℂ) × ℂ × ℂ | scaled e p.1 p.2} := by
  unfold scaled
  rw [Set.ofPred_and]
  have x := continuous_fst (X:=ℂ) (Y:=ℂ)
  have y := continuous_snd (X:=ℂ) (Y:=ℂ)
  apply IsClosed.inter
  · exact isClosed_le ((((y.comp continuous_fst).dist (y.comp continuous_snd)).div_const _).rpow_const
      (fun _ ↦ Or.inr (by positivity)))
      ((((x.comp continuous_fst).dist (x.comp continuous_snd)).div_const _).rpow_const
        (fun _ ↦ Or.inr (sub_nonneg.mpr l.le)))
  exact isClosed_le ((((x.comp continuous_fst).dist (x.comp continuous_snd)).div_const _).rpow_const
    (fun _ ↦ Or.inr (by positivity)))
    ((((y.comp continuous_fst).dist (y.comp continuous_snd)).div_const _).rpow_const
      (fun _ ↦ Or.inr (sub_nonneg.mpr l.le)))

public lemma scaled.iff (l : ‖e‖ < 1) (m : scaled e b₁ b₂) :
    b₁.1 = b₂.1 ↔ b₁.2 = b₂.2 := by
  constructor
  · intro h
    have k := m.1
    rw [h,dist_self,zero_div,Real.zero_rpow (sub_pos.mpr l).ne'] at k
    by_contra s
    exact k.not_gt (Real.rpow_pos_of_pos (div_pos (dist_pos.mpr s) (by norm_num)) _)
  intro h
  have k := m.2
  rw [h,dist_self,zero_div,Real.zero_rpow (sub_pos.mpr l).ne'] at k
  by_contra s
  exact k.not_gt (Real.rpow_pos_of_pos (div_pos (dist_pos.mpr s) (by norm_num)) _)

@[expose] public def paired (T : ℂ → ℂ × ℂ → ℂ) (e : ℂ) (v : ℂ × ℂ) (i : ℕ) :=
  (track (T 0) v.1 i,track (T e) v.2 i)

public lemma pair_motion (l : ‖e‖ < 1) (u : Label) (p : u.2.val ≠ 0) (i j : ℕ) :
    scaled e (paired T e (A.loc u 0,A.loc u e) i) (paired T e (A.loc u 0,A.loc u e) j) := by
  have h := A.label_source u
  by_cases b : i = j
  · subst j
    simp only [scaled,dist_self,zero_div,Real.zero_rpow (sub_pos.mpr l).ne',
      Real.zero_rpow (show 1+‖e‖ ≠ 0 by positivity),le_refl,and_self]
  have d (z) (t : z ∈ ball (0:ℂ) 1) :
      A.post (A.loc u 0) i z - A.post (A.loc u 0) j z ≠ 0 := by
    have r := mem_ball_zero_iff.mp t
    rw [A.post_label r,A.post_label r]
    apply sub_ne_zero.mpr
    have m := mem_ball_zero_iff.mp u.2.property
    exact (((A.label u.1).inside r m).inject
      (by rw [(A.label u.1).weight r m];exact p)).ne b
  have t := estimate l (A.post_analytic h i) (A.post_analytic h j)
    (fun _ ↦ A.post_size h i) (fun _ ↦ A.post_size h j) d
  rw [A.post_label l,A.post_label l,A.post_label (by norm_num : ‖(0:ℂ)‖ < 1),
    A.post_label (by norm_num : ‖(0:ℂ)‖ < 1)] at t
  exact t

public lemma g_cont (l : ‖e‖ < 1) (U : ↑components) (m : ‖w‖ < 1) :
    ContinuousAt ((A.label U).g e) w :=
  (((A.label U).analytic (e,w) (in_bidisk.mpr ⟨l,m⟩)).comp_of_eq
    (show AnalyticAt ℂ (fun z ↦ (e,z)) w from analyticAt_const.prod analyticAt_id) rfl).continuousAt

public lemma dense_labels (l : ‖e‖ < 1) :
    A.graph e ⊆ closure {p | ∃ u : Label, u.2.val ≠ 0 ∧ p = (A.loc u 0,A.loc u e)} := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨⟨U,w⟩,rfl⟩
  by_cases k : w.val = 0
  · have m := mem_ball_zero_iff.mp w.property
    have v := (A.g_cont (by norm_num : ‖(0:ℂ)‖ < 1) U m).prodMk_nhds (A.g_cont l U m)
    refine isClosed_closure.mem_of_tendsto
      (v.mono_left (nhdsWithin_le_nhds (s:={w.val}ᶜ))) ?_
    rw [k]
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1))] with z hz b
    exact subset_closure ⟨(U,⟨z,b⟩),hz,rfl⟩
  exact subset_closure ⟨(U,w),k,rfl⟩

public theorem post_distortion (l : ‖e‖ < 1) (h : x ∈ closure attracting) (i j : ℕ) :
    scaled e ((quad x)^[i] 0,A.post x i e) ((quad x)^[j] 0,A.post x j e) := by
  have m := (A.trace_spec h).2.2 e l
  have c := A.confined_trace (by norm_num : ‖(0:ℂ)‖ < 1) h
  rw [(A.trace_spec h).2.1] at c
  have t := A.confined_trace l h
  have u (i) : ContinuousAt (fun v ↦ paired T e v i) (x,A.trace x e) :=
    ((c.path i).continuousAt.tendsto.comp (continuous_fst.tendsto (x,A.trace x e))).prodMk_nhds
      ((t.path i).continuousAt.tendsto.comp (continuous_snd.tendsto (x,A.trace x e)))
  obtain ⟨s,g,b⟩ := mem_closure_iff_seq_limit.mp (A.dense_labels l m)
  have d : scaled e (paired T e (x,A.trace x e) i) (paired T e (x,A.trace x e) j) := by
    apply (scaled_pair_closed l).mem_of_tendsto
      (((u i).tendsto.comp b).prodMk_nhds ((u j).tendsto.comp b))
    refine Eventually.of_forall fun n ↦ ?_
    obtain ⟨w,p,t⟩ := g n
    simp only [Function.comp_apply,t]
    exact A.pair_motion l w p i j
  simpa only [paired,post,track,A.initial x] using d

public theorem post_eq_iff (l : ‖e‖ < 1) (h : x ∈ closure attracting) (i j : ℕ) :
    A.post x i e = A.post x j e ↔ (quad x)^[i] 0 = (quad x)^[j] 0 :=
  ((A.post_distortion l h i j).iff l).symm

end Atlas

end
end MandelbrotArea.Periods.Perturbation
