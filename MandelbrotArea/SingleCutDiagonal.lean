module

public import MandelbrotArea.SingleCutReflect
public import MandelbrotArea.SingleCutRetract

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Diagonals pull back through a cut
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {A : Type*} {R S : A → A → Prop} {f g : A → A} {o a b c : A}

/-- Pull the diagonal property through one cut. The two routes ensure
the neighbors are connected off the branch vertex if neither is that vertex. -/
public theorem SingleCut.diagonals (h : SingleCut R S f o)
    (r : ∀ ⦃a c⦄, S a c → S c a) (w : Diagonals S g) :
    Diagonals R (g ∘ f) := by
  intro a b c i l q d
  have u : a ≠ o → c ≠ o → Away R o a c := by
    intro v z
    rcases eq_or_ne b o with rfl|s
    · exact d
    exact ((Away.refl v).next i s).next l z
  obtain ⟨k,e⟩ := w (h.send i) (h.send l) (h.distinct u q) (h.detour i l d)
  exact ⟨h.reflect r u q k,e⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
