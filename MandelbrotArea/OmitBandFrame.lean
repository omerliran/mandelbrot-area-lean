module

public import MandelbrotArea.OmitBandBasic
import Mathlib.Tactic.Linarith

/-!
# Translating an avoided test band into the uncharged part of a period
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {i : Idx} {R : Set (Lane S × Bool)} {z : ℂ}

public theorem Layout.frame_point (m : z ∈ S.freeStrips i R) :
    ∃ n : ℤ, z + ((n:ℝ)*S.width i:ℝ) ∈ S.freeFrame i R := by
  obtain ⟨E, a, avoid, hz, h⟩ := m
  obtain ⟨n, inside, -⟩ := existsUnique_add_zsmul_mem_Ico (S.width_pos i) z.re (S.seam i)
  refine ⟨n, ?_, ?_⟩
  · simpa only [band, mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, add_zero] using hz
  rw [Complex.add_re, Complex.ofReal_re]
  refine ⟨by simpa only [frame, zsmul_eq_mul] using inside, ?_⟩
  obtain ⟨F, rel, start, shift⟩ := Passage.roll a n
  have span := Passage.span_eq rel
  rw [E.span_log, F.span_log] at span
  intro covered
  obtain ⟨k, hit⟩ := mem_iUnion.mp covered
  let A := Lane.station k.val
  change z.re + n * S.width i ∈ A.piece i at hit
  by_cases label : i = A.label
  · rw [Entry.piece, ite_eq_left label, Passage.middle, mem_Ioo] at hit
    have same : F.start = A.route.start := by rw [start, A.anchored, label]
    have ne : F ≠ A.route := fun e => avoid k.val k.property (e ▸ rel)
    rcases Passage.order same ne with left | right
    · linarith only [span, shift, h.2, hit.1, left]
    · linarith only [shift, h.1, hit.2, right]
  · rw [Entry.piece, ite_eq_right label] at hit
    exact notMem_empty _ hit

end MandelbrotArea.Periods.Renorm.Coverage.Surface
