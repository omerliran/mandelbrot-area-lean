module

public import MandelbrotArea.MoveHitBasic

/-!
# A deck transformation preserves the size of a family of lifted components
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {P Q : ℂ → ℂ} {𝒱 : Set (Set ℂ)}

public theorem Deck.card_move (d : Deck P Q) (g : 𝒱 ⊆ B.lifted P) :
    (((fun Z => Q '' Z) '' 𝒱).Finite ↔ 𝒱.Finite) ∧
    ((fun Z => Q '' Z) '' 𝒱).ncard = 𝒱.ncard := by
  have undo : LeftInvOn (fun Z => invFunOn Q disk '' Z) (fun Z => Q '' Z) 𝒱 :=
    fun _ hz => d.undo_set (Layout.lifted_sub (g hz))
  exact ⟨finite_image_iff undo.injOn, undo.injOn.ncard_image⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
