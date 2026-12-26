module

public import MandelbrotArea.NestedBandBasic
import Mathlib.Tactic.NormNum

/-!
# A strip lift chosen by the lower collar of the smaller island
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {B D : Layout Idx} {α : Idx → ℝ} {ε : ℝ}

public theorem ThinEnds.match_strip (h : ThinEnds B D α ε) (i : Idx) :
    ∃ f, LowMatch B D i (α i) f := by
  have small := (h.le i).trans h.small.le
  have quarter : (1:ℝ)/4 ≤ 1/2 := by norm_num
  have whole := (small.trans quarter).trans (half_lt_self one_pos).le
  have maps : MapsTo (B.strip i) (band 1) D.region :=
    fun _ m => h.region (B.strip_in i m)
  obtain ⟨δ,p,q⟩ := B.approaches i _ (D.pool_open i (h.pos i) whole) (h.fit i)
  have sub : band (min δ 1) ⊆ band 1 := band_thin (min_le_right _ _)
  have low : MapsTo (B.strip i) (band (min δ 1)) (D.strip i '' band (α i)) := by
    intro z m
    exact (q (band_thin (min_le_left _ _) m)).resolve_left
      (fun k => disjoint_left.mp (D.misses i) k (maps (sub m)))
  have conn := band_connected (lt_min p one_pos)
  obtain ⟨x,m⟩ := conn.nonempty
  obtain ⟨y,n,e⟩ := low m
  obtain ⟨f,c,b,o,j⟩ := D.lift_strip i (band_open _) (band_simple one_pos)
    (B.strip_reg i) maps (sub m) (band_thin whole n) e
  have v := D.stays_low i conn.isPreconnected (c.continuousOn.mono sub) (b.mono_left sub)
    (fun z u => by rw [o _ (sub u)]; exact image_mono (band_thin small) (low u))
    m (j.symm ▸ band_thin small n)
  refine ⟨f,c,b,o,_,lt_min p one_pos,fun z u => ?_⟩
  obtain ⟨w,k,l⟩ := low u
  have eq := D.same_height i (band_thin quarter (v u)) (band_thin (small.trans quarter) k)
    ((o z (sub u)).trans l.symm)
  exact ⟨(v u).1,eq.trans_lt k.2⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
