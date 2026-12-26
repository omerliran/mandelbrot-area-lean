module

public import MandelbrotArea.ReturnIslandsBasic

/-!
# The central island at the initial and return stages
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m n k : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ}
  {δ s : ℝ} {b : Sizes} {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
  {S T : Layout (Fin (m+1))}

public theorem AtStage.center_size (v : AtStage S x ψ φ s G k 0)
    (d : MarkedBlock δ b m n x ψ φ s G k P) (p : δ ≤ 1/2) :
    Metric.diam (S.island 0) ≤ 2*Metric.diam (Windows.piece m x ψ φ s G 0 (k+1)) := by
  rw [v.base_piece, Fin.val_zero]
  exact d.block.diameter p

public theorem AtStage.contains_zero (q : AtStage T x ψ φ s G k (m+1))
    (d : MarkedBlock δ b m n x ψ φ s G k P) : (0:ℂ) ∈ T.island 0 := by
  rw [q.2, Fin.val_zero]
  exact interior_subset (d.mark (Nat.zero_le m) (by omega : m+1 ≤ 8*(m+1)))

public theorem AtStage.initial_zero (v : AtStage S x ψ φ s G k 0)
    (d : MarkedBlock δ b m n x ψ φ s G k P) : (0:ℂ) ∈ S.island 0 := by
  rw [v.2, Fin.val_zero]
  exact interior_subset (d.mark (Nat.zero_le m) (Nat.zero_le _))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
