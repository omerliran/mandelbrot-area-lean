module

public import MandelbrotArea.ReturnStripBasic

/-!
# Selecting a full strip lift through a prescribed low value
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m : ℕ} {x z : ℂ} {h : ℝ} {S : Layout (Fin (m+1))} {K : Set ℂ}
  {H : ℂ → ℂ}

public theorem ReturnPair.select (p : ReturnPair S x K h)
    (d : ReturnInverse x m (S.pool 0 h) H)
    (a₀ : z ∈ band h) (l : h < 1/2) :
    ∃ g, OverStrip S 0 x (m+1) g ∧ quad x (g z) = H (S.strip 0 z) := by
  have hz : z ∈ band 1 := band_thin (l.le.trans (half_le_self zero_le_one)) a₀
  have mem : S.strip 0 z ∈ S.pool 0 h := Or.inr (mem_image_of_mem _ a₀)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (H (S.strip 0 z) - x) (by decide : 0 < 2)
  have val : quad x y = H (S.strip 0 z) := by rw [quad, hy, sub_add_cancel]
  obtain ⟨F, sheet, start⟩ := rawSheet_through S.cover p.clear ((S.side 0).into hz)
    ((d.value mem val).trans ((S.side 0).cover hz))
  have phys : PhysicalSheet S (quad x)^[m+1] F := ⟨sheet.analytic.continuousOn, sheet.over⟩
  exact ⟨_, phys.over_strip p.clear 0, (congrArg (quad x) start).trans val⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
