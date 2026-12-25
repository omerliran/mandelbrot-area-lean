module

public import MandelbrotArea.LittleBoundaryTest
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
# Matching boundary points by a weighted distance estimate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Rim
open Motion Outside Renorm Renorm.Julia Renorm.Access
open RiemannSphere OneDimension
open Surgery.Flow
open Backward.Tube.Slice (ann)
open Complex (exp)
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}

public lemma test_norm (h : c ∈ M) (i : z ∉ body c) (x : ℂ) :
    ‖test c x (Julia.coord c z)‖ = value c z * ‖z-x‖ := by
  rw [test_eq _ _ (parameter h i),invert h i,norm_mul,coord_norm]

public lemma limit_bound (h : c ∈ M) (u : x ∈ body c) (p : 0 < ε)
    (b : 0 ≤ C) (l : C < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∉ body c, ∀ w ∉ body c,
      ‖mobius (Julia.coord c z) (Julia.coord c w)‖ ≤ C →
      value c z * ‖z-x‖ < δ → value c w * ‖w-x‖ < ε := by
  obtain ⟨A,m⟩ := test_bound h x
  let L := (1+C)*(Real.log A-Real.log ε)
  refine ⟨Real.exp (Real.log A-L/(1-C)),Real.exp_pos _,fun z i w k t v ↦ ?_⟩
  have d := harnack h u m (parameter h i) (parameter h k) l t
  rw [test_norm h i,test_norm h k] at d
  have e : 0 < value c z * ‖z-x‖ :=
    mul_pos (value_pos _ _) (norm_pos_iff.mpr (sub_ne_zero.mpr fun a ↦ i (a.symm ▸ u)))
  have j := (Real.log_lt_iff_lt_exp e).mpr v
  have q : L < (Real.log A-Real.log (value c z * ‖z-x‖)) * (1-C) :=
    (div_lt_iff₀ (sub_pos.mpr l)).mp (by linarith)
  by_contra! r
  have g := mul_le_mul_of_nonneg_left (Real.log_le_log p r) (show 0 ≤ 1+C by positivity)
  unfold L at q
  linarith only [g,d,q]

/-- The target weighted distance cannot stay positive near a boundary
point of the source. No local connectivity of the filled set is used. -/
public lemma fixed (h : c ∈ M) (u : x ∈ frontier (body c)) (d : Continuous f)
    (m : MapsTo f (body c)ᶜ (body c)ᶜ) (l : r < 1) (b : 0 ≤ C) (t : C < 1)
    (q : ∀ z ∉ body c, r < value c z →
      ‖mobius (Julia.coord c z) (Julia.coord c (f z))‖ ≤ C) : f x = x := by
  rw [frontier_eq_closure_inter_closure,(body_compact h).isClosed.closure_eq] at u
  by_contra ne
  let D := fun z ↦ value c z * ‖z-x‖
  have a : Continuous D := (value_cont c).mul (continuous_id.sub continuous_const).norm
  have j : 0 < D (f x) := mul_pos (value_pos _ _) (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  obtain ⟨ε,p,e⟩ := exists_between j
  obtain ⟨δ,s,g⟩ := limit_bound h u.1 p b t
  have w : ∀ᶠ z in 𝓝 x, r < value c z ∧ D z < δ ∧ ε < D (f z) := by
    have v : r < value c x := by rwa [(Julia.body_iff h).mp u.1]
    have i : D x < δ := by simpa [D] using s
    exact ((value_cont c).continuousAt.eventually (lt_mem_nhds v)).and
      ((a.continuousAt.eventually (gt_mem_nhds i)).and
        ((a.comp d).continuousAt.eventually (lt_mem_nhds e)))
  obtain ⟨z,⟨r₀,p₀,v⟩,k⟩ := mem_closure_iff_nhds.mp u.2 _ w
  exact (g z k _ (m k) (q _ k r₀) p₀).not_ge v.le

/-- Large potential lies in any specified open neighborhood of the full
filled set. Only one parameter is needed. -/
public lemma threshold (h : c ∈ M) (o : IsOpen U) (k : body c ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z, r < value c z → z ∈ U := by
  let S := {z | (1:ℝ)/2 ≤ value c z} \ U
  have m : IsCompact S := (value_compact c (by norm_num : (0:ℝ) < 1/2)).diff o
  by_cases e : S.Nonempty
  · obtain ⟨x,j,q⟩ := m.exists_isMaxOn e (value_cont _).continuousOn
    refine ⟨value c x,value_pos _ _,lt_of_le_of_ne (value_le _ _)
      (fun a ↦ j.2 (k ((Julia.body_iff h).mpr a))),fun z i ↦ ?_⟩
    by_contra l
    exact i.not_ge (q (show z ∈ S from ⟨le_trans j.1 i.le,l⟩))
  refine ⟨1/2,by norm_num,by norm_num,fun z i ↦ ?_⟩
  by_contra l
  exact e ⟨z,i.le,l⟩

end Rim
end
end MandelbrotArea.Periods.Parapuzzle
