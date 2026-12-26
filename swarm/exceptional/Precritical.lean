import KB.SwarmCoverage
import MandelbrotArea.RimReturnGapFactorUniform

/-!
# Precritical landings and nullity

This uses the frozen predicates of the swarm. The uniform bound is
independent of the parameter. Nonperiodicity of the critical point
excludes zero among the witnesses. The area conclusion is independent
of the choice of landing.
-/

namespace ScienceJournal

namespace MandelbrotArea.Periods

/-- A precritical landing with no earlier visit closer by a factor B. -/
def PrecriticalLandings (c : ℂ) (A B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (z : ℂ) (m : ℕ), 0 < ‖z‖ ∧ ‖z‖ < ε ∧ 0 < m ∧
    (quad c)^[m] z = 0 ∧ ‖deriv ((quad c)^[m]) z‖ ≤ A ∧
    ∀ i < m, ‖z‖ ≤ B * ‖(quad c)^[i] z‖

end MandelbrotArea.Periods

theorem precritical_and_null :
    (∀ B : ℝ, 1 < B → ∃ A : ℝ, 0 < A ∧ ∀ c : ℂ,
    MandelbrotArea.Periods.Renorm.InfiniteReturns c →
    MandelbrotArea.Periods.PrecriticalLandings c A B) ∧
  MeasureTheory.volume {c : ℂ | MandelbrotArea.Periods.Renorm.InfiniteReturns c} = 0 := by
  refine ⟨?_, infinite_returns_null⟩
  intro B hB
  obtain ⟨A, hA, u⟩ :=
    _root_.MandelbrotArea.Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor.uniform hB
  refine ⟨A, hA, ?_⟩
  intro c hc ε he
  have h := MandelbrotArea.Periods.returns_to_project hc
  obtain ⟨m, hm, z, hz, landed, comparable, small⟩ := u c h ε he
  refine ⟨z, m, ?_, hz, hm, landed, ?_, comparable⟩
  · apply norm_pos_iff.mpr
    intro e
    subst z
    obtain _ | n := m
    · exact (lt_irrefl 0) hm
    exact h.no_center n ((_root_.MandelbrotArea.Periods.zero_start c n).symm.trans landed)
  · change ‖deriv ((_root_.MandelbrotArea.quad c)^[m]) z‖ ≤ A
    rw [(_root_.MandelbrotArea.Periods.state c z m).2.deriv]
    exact small

#print axioms precritical_and_null

end ScienceJournal
