module

public import MandelbrotArea.SatelliteBirth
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
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.OpenMapping

/-!
Finding a single child in a finite period fiber

Rotate an attracting cycle to the marking selected by its center.
At fixed period the finitely many components and finitely many
rotations give a closed cover after taking graph closures.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {c p : ℂ} {m k q : ℕ} {f : ℂ → ℂ × ℂ}

@[expose] public def turn (i : ℕ) (x : ℂ × ℂ) := (x.1,move i x)

public lemma turn_analytic (i : ℕ) (x : ℂ × ℂ) : AnalyticAt ℂ (turn i) x :=
  analyticAt_fst.prod (an_move i x)

public def marked (q : ℕ) : Set (ℂ × ℂ) :=
  ⋃ U ∈ Collar.block q, ⋃ i ∈ Finset.range q,
    turn i ⁻¹' closure (graph (inverseBranch (central U)))

public lemma closed_marked (q : ℕ) : IsClosed (marked q) := by
  refine (Collar.block q).finite_toSet.isClosed_biUnion fun U _ ↦
    (Finset.range q).finite_toSet.isClosed_biUnion fun i _ ↦ ?_
  exact isClosed_closure.preimage (continuous_iff_continuousAt.mpr
    fun _ ↦ (turn_analytic _ _).continuousAt)

public lemma in_marked (s : ExactMark c p q) (h : ‖mulAt c p q‖ < 1) :
    (c,p) ∈ marked q := by
  obtain ⟨U,d,l⟩ := exact_component s h
  have v : index (central U)+1 = q := by
    rw [index,central_spec,Nat.sub_add_cancel (period_pos _),d]
  let B := inverseBranch (central U)
  have e : c ∈ B.g '' ball 0 1 := by rw [← Dirichlet.image] at l; exact l
  obtain ⟨t,ht,rfl⟩ := e
  have a : Attracts (B.g t) p q :=
    ⟨v ▸ Nat.succ_pos _,s.1,_,(state _ _ _).2,h⟩
  have z := (B.multiplier ht).1
  rw [v] at z
  obtain ⟨i,u,b⟩ := a.same_orbit z
  refine mem_iUnion₂.mpr ⟨U,Collar.mem_block.mpr d,
    mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr u,?_⟩⟩
  exact subset_closure ⟨t,ht,Prod.ext rfl b.symm⟩

public theorem Source.drop (h : Source c p m k f) :
    ∃ (V : ↑components) (i : ℕ), period V = m*k ∧ i < m*k ∧
      Drop (central V) c (point c p i) m k := by
  have v := (closed_marked (m*k)).mem_of_frequently_of_tendsto
    (h.birth.mono fun _ w ↦ in_marked w.1 w.2) tendsto_id
  obtain ⟨V,l,t⟩ := mem_iUnion₂.mp v
  obtain ⟨i,r,e⟩ := mem_iUnion₂.mp t
  have per := Collar.mem_block.mp l
  have j : index (central V)+1 = m*k := by
    rw [index,central_spec,Nat.sub_add_cancel (period_pos _),per]
  refine ⟨V,i,per,Finset.mem_range.mp r,e,h.positive,?_,j,?_⟩
  · rw [j]
    exact (Nat.mul_lt_mul_of_pos_left h.many h.positive).trans_eq' (Nat.mul_one _)
  · have y : point c p (i%m) = point c p i :=
      (show IsPeriodicPt (quad c) m p from h.exact.1).iterate_mod_apply i
    rw [← y]
    rcases Nat.eq_zero_or_pos (i%m) with z|z
    · rw [z]
      exact h.exact
    · exact short_twice h.exact z (Nat.mod_lt _ h.positive)

end NeutralCycle

end
end MandelbrotArea.Periods

