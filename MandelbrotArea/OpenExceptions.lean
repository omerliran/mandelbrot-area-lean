module

public import MandelbrotArea.NeutralBoundary
public import MandelbrotArea.FiniteBoundary
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Pointwise restrictions in every open exceptional region

The exclusion of collisions and neutral cycles holds everywhere
in the interior. It does not require removing a further null set.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.NeutralCycle
noncomputable section

variable {c p z b : ℂ} {m n q : ℕ} {r : ℝ}

open ReturnJet

public lemma thick {S : Set ℂ} (a : c ∈ interior S) : ThickAt S c := by
  obtain ⟨r,p,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp a)
  intro k
  refine ⟨r/((k:ℝ)+1),by positivity,fun t j u w l ↦ ⟨w,h ?_,by simpa using j.le⟩⟩
  rw [mem_ball,dist_comm]
  have b := (le_div_iff₀ (show 0 < (k:ℝ)+1 by positivity)).mp u
  nlinarith

public lemma interior_aperiodic (a : c ∈ interior exceptional) :
    Injective (point c 0) := by
  have f : ¬ finiteCritical c := by
    intro h
    exact (CenterCount.finite_boundary h (fun l ↦
      (interior_subset a).2 (centers_subset l))).1.2
        (interior_mono (show exceptional ⊆ M from sdiff_subset) a)
  suffices ∀ i j, i < j → point c 0 i ≠ point c 0 j from
    fun i j e ↦ (lt_trichotomy i j).elim (fun h ↦ (this _ _ h e).elim)
      (fun h ↦ h.elim id (fun h ↦ (this _ _ h e.symm).elim))
  intro i j l e
  apply f
  apply finite_of_repeat (i := i) (j := j-i) _ (by omega)
  change (quad c)^[j-i] ((quad c)^[i] 0) = _
  rw [← iterate_add_apply,Nat.sub_add_cancel l.le]
  exact e.symm

public theorem interior_residual : interior exceptional ⊆ residual := by
  intro c h
  have a := interior_subset h
  have t := thick h
  have s := slow_of_thick (show exceptional ⊆ M from sdiff_subset) a t
  have v : c ∉ neutral := fun l ↦ (boundary l).2
    (interior_mono (show exceptional ⊆ M from sdiff_subset) h)
  refine ⟨a.1,repelling_of_exceptional a v,?_,t,s,cancellation s⟩
  intro m n k
  exact Nat.succ.inj (interior_aperiodic h (a₁ := m+1) (a₂ := n+1)
    ((zero_start c m).trans (k.trans (zero_start c n).symm)))

public theorem interior_eq : interior exceptional = interior residual :=
  subset_antisymm (interior_maximal interior_residual isOpen_interior)
    (interior_mono (fun _ h ↦ exceptional_of_repelling h.1 h.2.1))

end
end MandelbrotArea.Periods.NeutralCycle
