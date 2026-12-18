module

public import MandelbrotArea.FatouUniform
public import MandelbrotArea.OpenExceptions
public import MandelbrotArea.ExceptionalReduction
public import MandelbrotArea.CoverageFrontier
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise recurrence on the residual locus and exact exceptional interiors
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

/-- A pointwise implication. The cancellation required of a residual
parameter would contradict the nonzero sum if exponential growth held. -/
public theorem residual_no_expansion (h : c ∈ residual) : ¬ Expanding c := by
  intro g
  obtain ⟨p,s⟩ := expanding_data g
  exact SummableOrbit.nonvanish c h.1 p s (h.2.2.2.2.2 g).tsum_eq

/-- The recurrence conclusion holds everywhere on the residual set,
including the entire possible open exceptional locus. -/
public theorem residual_eq_recurrent : residual = recurrentPart := by
  refine Subset.antisymm (fun c h ↦ ?_) (fun _ h ↦ h.1)
  have d := residual_no_expansion h
  exact ⟨h,d,on_julia h.1 h.2.1,fun _ p ↦ late h.2.1 (returns h.1 h.2.1 d) p⟩

public theorem interior_recurrent : interior exceptional ⊆ recurrentPart :=
  residual_eq_recurrent ▸ NeutralCycle.interior_residual

/-- Simplify the cumulative exceptional set from the independent proof.
The three extra exclusions follow pointwise. -/
public theorem core_iff :
    c ∈ coreExceptional ↔ c ∈ recurrentPart ∧ Controlled c ∧ ¬ Ample c := by
  rw [← residual_eq_recurrent]
  constructor
  · rintro ⟨_,r,t,_,_,_,v⟩
    exact ⟨r,t,v⟩
  rintro ⟨r,t,v⟩
  have d := residual_no_expansion r
  exact ⟨exceptional_of_repelling r.1 r.2.1,r,t,slowRate_of_controlled t,
    fun u ↦ d (expanding u),d,v⟩

public theorem interior_core : interior exceptional ⊆ coreExceptional := by
  intro c h
  have t := interior_mono (show exceptional ⊆ M from sdiff_subset) h
  obtain ⟨r,p,u⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp t)
  refine core_iff.mpr ⟨interior_recurrent h,?_,fun v ↦ (Landing.ample_boundary v).2 t⟩
  refine ⟨r/2,fun _ ↦ 0,half_pos p,fun _ ↦ by norm_num,by simp,?_⟩
  intro n w m
  have k : w ∈ closedBall c (r/2) := by simpa [Periods.radius] using m
  exact (critical_bound (u (closedBall_subset_ball (half_lt_self p) k)) n).trans (by norm_num)

public theorem interior_core_eq : interior coreExceptional = interior exceptional :=
  Subset.antisymm (interior_mono (fun _ h ↦ h.1)) (interior_maximal interior_core isOpen_interior)

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
