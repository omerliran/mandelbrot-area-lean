module

public import MandelbrotArea.StripArcBasic

/-!
# Terminal strip coordinates on an open physical arc
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {i : Idx} {Q G : ℂ → ℂ} {η : C(I,ℂ)} {v : I → ℂ}

public theorem RimLift.terminal (h : RimLift S Q G η v)
    (u : LowFinish (S.side i) v) :
    StripArc S i Q η ((S.side i).place ∘ v) := by
  refine ⟨(S.side i).orient.channel_reg.continuousOn.comp h.cont h.inside,
    (S.side i).orient.to_band.comp h.inside, ?_, ?_⟩
  · intro t ht
    have m : (S.side i).place (v t) ∈ band 1 := (S.side i).orient.to_band (h.inside ht)
    have a : (S.side i).lift ((S.side i).place (v t)) = v t :=
      (S.side i).orient.inverse.1 (h.inside ht)
    change (S.side i).chart ((S.side i).place (v t)) = Q (η t)
    rw [(S.side i).cover m, a, h.project ht]
  · intro δ p
    obtain ⟨t,lt,r⟩ := u δ p
    filter_upwards [Ioo_mem_nhdsLT lt] with y hy
    have m := r hy
    exact ⟨((S.side i).orient.to_band m.1).1, m.2⟩

public theorem RimLift.physical_arc (h : RimLift S Q G η v) (i : Idx) :
    EqOn (G ∘ (S.side i).lift ∘ ((S.side i).place ∘ v)) η (Ioo 0 1) := by
  intro t ht
  exact (congrArg G ((S.side i).orient.inverse.1 (h.inside ht))).trans (h.along t ht).symm

end MandelbrotArea.Periods.Renorm.Coverage.Surface
