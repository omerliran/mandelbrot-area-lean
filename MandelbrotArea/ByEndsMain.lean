module

public import MandelbrotArea.ByEndsUnique
public import MandelbrotArea.ByEndsTransfer
public import MandelbrotArea.ByEndsDeck
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Identifying long physical classes across nested layouts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S B D : Layout Idx} {i j : Idx}
  {X Y X' Y' : Side S} {W Z : Side B} {A C : Side D} {r s ε : ℝ}
  {α : Idx → ℝ} {f g F : ℂ → ℂ} {γ η ρ τ ξ : C(I,ℂ)}
variable {R : Passage B} {T : Passage D}

/-- A single marked path class survives the inclusion. It suffices
to choose a witness at height one quarter on the original layout. -/
public theorem ThinEnds.by_ends [Fintype Idx] (h : ThinEnds B D α ε)
    (a : Raises D.proj B.proj disk F) (u : Aligned F ε W A) (v : Aligned F ε Z C) :
    ByEnds W Z τ ↔ ByEnds A C τ := by
  have p : (0:ℝ) < 1/4 := by norm_num
  have q : (1:ℝ)/4 < 1/2 := by norm_num
  obtain ⟨i,_⟩ := W.canonical
  have b : 0 < 1/4 + ε := add_pos p ((h.pos i).trans_le (h.le i))
  have c : 1/4 + ε < 1/2 := by linarith only [h.small]
  have go {ξ : C(I,ℂ)} (m : AtSides W Z (1/4) ξ) : ByEnds A C ξ :=
    (h.at_sides a u v m p (by norm_num)).byEnds b c
  refine ⟨fun k => go (k.at_height h.apart p q),fun k => ?_⟩
  obtain ⟨ξ,m⟩ := Layout.at_sides h.apart W Z p q
  have e := (go m).unique k h.inner_apart
  rw [← h.marks] at e
  exact (m.same e).byEnds p q

/-- Every long passage in the later layout is represented by a
member of the initial list, as a class in the marked physical plane. -/
public theorem ThinEnds.base_class [Fintype Idx] (h : ThinEnds B D α ε)
    (a : Raises D.proj B.proj disk F) (e : ε ≤ 1/100)
    (T : Passage D) (u : 6 ≤ T.span) :
    ∃ j : Lane B × Bool, ∀ τ, ByEnds T.start T.finish τ ↔
      ByEnds (Lane.oriented j).start (Lane.oriented j).finish τ := by
  obtain ⟨R,m,_,j,l⟩ := h.base_lane a e T u
  exact ⟨j,fun _ => (h.by_ends a m.1 m.2).symm.trans l.ends⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
