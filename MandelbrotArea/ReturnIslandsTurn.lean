module

public import MandelbrotArea.ReturnIslandsBasic

/-!
# The intermediate return islands agree with their initial pieces
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m k i : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {s : ℝ} {G : ℕ → ℂ → ℂ}
  {S T : Layout (Fin (m+1))}

public theorem AtStage.turn_island (v : AtStage S x ψ φ s G k 0)
    (q : AtStage T x ψ φ s G k (m+1-i)) (l : 0 < i) (p : i ≤ m) :
    T.island ⟨i,Nat.lt_succ_of_le p⟩ = S.island ⟨i,Nat.lt_succ_of_le p⟩ := by
  have t : turns m i (m+1-i) = 0 := by
    rw [turns, ite_eq_right l.ne']
    exact Nat.div_eq_of_lt (by omega)
  rw [q.2, v.base_piece, hole, Fin.val_mk, t, Nat.add_zero]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
