module

public import MandelbrotArea.RoundBoundBasic
import Ray.Dynamics.Multiple

/-!
# Pulling a continuous logarithm back through a strip lift
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {g : ℂ → ℂ} {R : ℝ}

public theorem Layout.round_log (S : Layout Idx) (i : Idx) (a : (0:ℂ) ∈ S.island i)
    (v₀ : ContinuousOn g (band 1)) (c₀ : MapsTo g (band 1) (band 1))
    (e₀ : ∀ z ∈ band 1, S.strip i (g z) = roundTurn R z) :
    ∃ J, LogOf (band 1) (roundTurn R) (J ∘ g) := by
  have free : 0 ∉ S.strip i '' band 1 := by
    rintro ⟨z, hz, e⟩
    exact (S.stripEnd i).misses z hz (e.symm ▸ a)
  obtain ⟨J, cont, eq⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (band_simple one_pos) (band_open 1) (S.strip_reg i).continuousOn free
  exact ⟨J, cont.comp v₀ c₀, fun z hz => (eq (c₀ hz)).trans (e₀ z hz)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
