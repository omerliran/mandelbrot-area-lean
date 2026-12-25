module

public import MandelbrotArea.CenterDiskSplit
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CoveringMap

/-!
# A continuum with two preimages on the Julia boundary
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Trail
open Motion Outside Renorm Renorm.Julia Renorm.Access Gluing Rim
open Renorm.Envelope
open RiemannSphere OneDimension
open Surgery.Flow
open Backward.Tube.Slice (ann)
open Complex (exp)
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {J L : ℂ → Set ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
private lemma collar (h : a ∈ M) (p : 0 < r) :
    external a '' band r = {z | r < value a z} ∩ (body a)ᶜ := by
  ext z
  constructor
  · rintro ⟨u,i,rfl⟩
    have v := band_sub p i
    exact ⟨show r < value a (external a u) by rw [slice_value h v.1 v.2];exact i.1,
      exterior h v⟩
  intro m
  refine ⟨Julia.coord a z,?_,invert h m.2⟩
  exact ⟨by rw [coord_norm]; exact m.1,(parameter h m.2).2⟩

public theorem rim (h : a ∈ M) : IsPreconnected (frontier (body a)) := by
  obtain ⟨r,j,v,t⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0:ℝ) < 1)
  let K := fun i ↦ {z | r i < value a z} ∩ (body a)ᶜ
  have k (i) : IsPreconnected (closure (K i)) := by
    unfold K
    rw [← collar h (v i).1]
    exact ((band_preconnected (v i).1).image _ ((slice_analytic h).continuousOn.mono
      (band_sub (v i).1))).closure
  have d (i) : IsCompact (closure (K i)) :=
    (value_compact a (v i).1).closure_of_subset fun z m ↦
      show r i ≤ value a z from (show r i < value a z from m.1).le
  have m (i) : closure (K (i+1)) ⊆ closure (K i) :=
    closure_mono fun _ l ↦ ⟨(j (Nat.lt_succ_self i)).trans l.1,l.2⟩
  suffices e : frontier (body a) = ⋂ i, closure (K i) by
    rw [e]
    exact nested_preconnected m d k
  rw [frontier_eq_closure_inter_closure,(body_compact h).isClosed.closure_eq]
  ext z
  rw [mem_iInter]
  constructor
  · intro g i
    apply mem_closure_iff_nhds.mpr
    intro D b
    have p : r i < value a z := by rw [(Julia.body_iff h).mp g.1];exact (v i).2
    obtain ⟨y,⟨a₀,a₁⟩,a₂⟩ := mem_closure_iff_nhds.mp g.2 _
      (inter_mem b ((value_cont a).continuousAt.eventually (lt_mem_nhds p)))
    exact ⟨y,a₀,a₁,a₂⟩
  intro q
  refine ⟨(Julia.body_iff h).mpr (le_antisymm (value_le _ _) ?_),
    closure_mono inter_subset_right (q 0)⟩
  refine le_of_tendsto t (Eventually.of_forall fun i ↦ ?_)
  exact closure_minimal (s:=K i) (t:={y | r i ≤ value a y}) (fun y l ↦
    show r i ≤ value a y from (show r i < value a y from l.1).le)
    (isClosed_le continuous_const (value_cont a)) (q i)

public lemma opposite (h : a ∈ M) (i : a ≠ 0) :
    ∃ x ∈ frontier (body a), -x ∈ frontier (body a) ∧ x ≠ -x := by
  obtain ⟨x,m,j⟩ := (body_compact h).exists_isMaxOn ⟨0,Julia.origin h⟩ continuous_norm.continuousOn
  have q : a ∈ body a := by
    have l : quad a 0 ∈ body a := Julia.forward (Julia.origin h) 1
    simpa [quad] using l
  have p : 0 < ‖x‖ := (norm_pos_iff.mpr i).trans_le (j q)
  have r : body a ⊆ closedBall 0 ‖x‖ := fun _ t ↦ mem_closedBall_zero_iff.mpr (j t)
  have u (y) (b : y ∈ body a) (e : ‖y‖ = ‖x‖) : y ∈ frontier (body a) := by
    refine ⟨subset_closure b,fun g ↦ ?_⟩
    have v := interior_mono r g
    rw [interior_closedBall _ p.ne',mem_ball_zero_iff] at v
    exact v.ne e
  have k : -x ∈ body a := by
    intro n
    cases n with
    | zero => exact (norm_neg x).trans_le (m 0)
    | succ n =>
      change ‖(quad a)^[n+1] (-x)‖ ≤ _
      rw [iterate_succ_apply,show quad a (-x) = quad a x by simp [quad],← iterate_succ_apply]
      exact m _
  exact ⟨x,u _ m rfl,u _ k (norm_neg _),fun e ↦ (norm_pos_iff.mp p)
    (by linear_combination e/2)⟩

end Trail
end
end MandelbrotArea.Periods.Parapuzzle
