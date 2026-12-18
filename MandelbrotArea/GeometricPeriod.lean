module

public import MandelbrotArea.GeometricArea
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Geometric convergence for an exact period

The period fiber is finite by the center polynomial. Taking the
smallest of its continuation widths proves simultaneous geometric
convergence of all the terms at that period.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace Collar
open Polynomial

public theorem finite (q : ℕ) : {U : ↑components | period U = q}.Finite := by
  let f (U : ↑components) := (central U).val
  have i : Injective f := by
    intro U V e
    exact (central_spec U).symm.trans ((congrArg componentOf
      (show central U = central V from Subtype.ext e)).trans (central_spec V))
  let S := ((gleason (q-1)).aroots ℂ).toFinset
  apply (S.finite_toSet.preimage i.injOn).subset
  intro U e
  have j : index (central U) = q-1 := by rw [index,central_spec,show period U = q from e]
  have t := (index_spec (central U)).1
  rw [j] at t
  exact Multiset.mem_toFinset.mpr (mem_aroots.mpr
    ⟨(gleason_monic _).1.ne_zero,(gleason_eval _ _).trans t⟩)

public def block (q : ℕ) : Finset ↑components := (finite q).toFinset

public theorem mem_block {q : ℕ} {U : ↑components} : U ∈ block q ↔ period U = q :=
  (finite q).mem_toFinset

public theorem area_block (q : ℕ) :
    area q = ∑ U ∈ block q, volume.real U.val := by
  have t := weighted_components (fun i ↦ if i = q then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul,tsum_ite_eq] at t
  rw [tsum_eq_sum (s:=block q) (fun U h ↦ ite_eq_right (mt mem_block.mpr h))] at t
  have a : volume (layer q) = ∑ U ∈ block q, volume U.val := t.symm.trans
    (Finset.sum_congr rfl fun _ h ↦ ite_eq_left (mem_block.mp h))
  rw [area,measureReal_def,a,ENNReal.toReal_sum (fun U _ ↦
    measure_ne_top_of_subset (component_sub U) Interior.finite_M)]
  rfl

public lemma smaller {U : ↑components} {r s : ℝ} (h : Collar U r) (v : 0 < s) (t : s ≤ r) :
    Collar U s :=
  ⟨v,t.trans h.le,h.analytic.mono (closedBall_subset_closedBall (by linarith)),
    fun _ hz ↦ h.equation _ (closedBall_subset_closedBall (by linarith) hz)⟩

public theorem simultaneous (S : Finset ↑components) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ U ∈ S, Collar U r := by
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,le_rfl,by simp [h]⟩
  obtain ⟨V,_,v⟩ := S.exists_min_image width h
  have z := spec V
  exact ⟨_,z.pos,z.le,fun U e ↦ (spec U).smaller z.pos (v U e)⟩

@[expose] public def partialPeriod (q N : ℕ) := ∑ U ∈ block q, sumTo U N

public theorem period_bound (q : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ N,
      area q - partialPeriod q N ∈ Icc 0 ((block q).card * tailCost r N) := by
  obtain ⟨r,p,e,t⟩ := simultaneous (block q)
  refine ⟨r,p,e,fun N ↦ ?_⟩
  rw [partialPeriod,area_block,← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun U h ↦ ((t U h).tail N).1,?_⟩
  exact (Finset.sum_le_sum fun U h ↦ ((t U h).tail N).2).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul])

end Collar

end
end MandelbrotArea.Periods
