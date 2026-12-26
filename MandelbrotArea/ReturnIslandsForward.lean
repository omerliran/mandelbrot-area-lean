module

public import MandelbrotArea.ReturnIslandsBasic
import MandelbrotArea.DiskSystemPiece

/-!
# The forward image of the central disk after one full return
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m n k : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {δ s : ℝ} {b : Sizes}
  {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {S : Layout (Fin (m+1))}

public theorem AtStage.return_image (v : AtStage S x ψ φ s G k 0)
    (d : MarkedBlock δ b m n x ψ φ s G k P) :
    (quad x)^[m+1] '' Windows.piece m x ψ φ s G 0 (k+1) = S.island 0 := by
  rw [v.base_piece, Fin.val_zero, iterate_succ', image_comp,
    ← d.block.legs.piece_image d.block.frame d.block.slice d.pos le_rfl k,
    d.block.legs.forward d.block.frame d.block.slice d.pos le_rfl k, Nat.mod_self]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
