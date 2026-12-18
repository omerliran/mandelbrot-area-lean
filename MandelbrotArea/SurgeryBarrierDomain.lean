module

public import MandelbrotArea.SurgeryBarrierExterior
public import MandelbrotArea.DerivativeRegion
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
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
# The largest centered disk and every larger sphere
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Barrier

open Visits

variable {u d e K α β' : ℝ} {Q : ℝ → ℂ} {Z : List ℝ}
  {F G : ℂ → ℂ}

open Sublevel

@[expose] public def radius (S : Set ℂ) (a : ℂ) := infDist a Sᶜ

public lemma outside_nonempty (j : Bornology.IsBounded S) : Sᶜ.Nonempty := by
  obtain ⟨d,v⟩ := isBounded_iff_forall_norm_le.mp j
  refine ⟨((|d|+1:ℝ):ℂ),fun m ↦ ?_⟩
  have t := v _ m
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)] at t
  linarith only [t,le_abs_self d]

public lemma radius_pos (h : IsOpen S) (j : Bornology.IsBounded S) (u : a ∈ S) :
    0 < radius S a := by
  apply (infDist_pos_iff_notMem_closure (outside_nonempty j)).mp
  rwa [h.isClosed_compl.closure_eq,notMem_compl_iff]

public lemma radius_disk (S : Set ℂ) (a : ℂ) : ball a (radius S a) ⊆ S := by
  simpa only [compl_compl,radius] using (ball_infDist_subset_compl (x:=a) (s:=Sᶜ))

public lemma disk_closure (h : IsOpen S) (j : Bornology.IsBounded S) (u : a ∈ S) :
    closedBall a (radius S a) ⊆ closure S := by
  rw [← closure_ball _ (radius_pos h j u).ne']
  exact closure_mono (radius_disk _ _)

public lemma touches (h : IsOpen S) (j : Bornology.IsBounded S) (u : a ∈ S) :
    ∃ x ∈ frontier S, dist x a = radius S a := by
  obtain ⟨x,v,y⟩ := h.isClosed_compl.exists_infDist_eq_dist (outside_nonempty j) a
  have t : dist x a = radius S a := (dist_comm _ _).trans y.symm
  exact ⟨x,⟨disk_closure h j u (mem_closedBall.mpr t.le),fun z ↦ v (interior_subset z)⟩,t⟩

public lemma maximum (h : Region S F B) (m : z ∈ closure S) : ‖F z‖ ≤ B :=
  Complex.norm_le_of_forall_mem_frontier_norm_le h.bounded
    h.ana.differentiableOn.diffContOnCl (fun x i ↦ (h.edge x i).le) m

public lemma crossing (h : Region S F B) (d : AnalyticOnNhd ℂ F univ)
    (u : a ∈ S) (v : radius S a ≤ r) :
    ∃ y, dist y a = r ∧ B ≤ ‖F y‖ := by
  have p := (radius_pos h.op h.bounded u).trans_le v
  obtain ⟨x,k,t⟩ := touches h.op h.bounded u
  obtain ⟨y,m,j⟩ := (isCompact_sphere a r).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr p.le)
    (d.continuousOn.norm.mono (subset_univ _))
  refine ⟨y,mem_sphere.mp m,?_⟩
  rw [← h.edge x k]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (d.differentiableOn.mono (subset_univ _)).diffContOnCl
  · rw [frontier_ball a p.ne']
    exact fun _ l ↦ j l
  rw [closure_ball _ p.ne']
  exact mem_closedBall.mpr (t.trans_le v)

end Barrier

end
end MandelbrotArea.Periods.Surgery
