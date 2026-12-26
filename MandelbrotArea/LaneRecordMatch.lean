module

public import MandelbrotArea.LaneRecordBasic
import Mathlib.Tactic.NormNum

/-!
# Matching physical paths with a common directed lane and disk sheet
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {l : Lane S × Bool} {f : ↥disk → ℂ}
  {τ ξ : C(I,ℂ)} {m j : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ}

public theorem Lane.record.same [Fintype Idx] (h : Lane.record l (P ∘ quad x)^[j] τ f)
    (v : Lane.record l (P ∘ quad x)^[j] ξ f)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : Cycles m x P) (pos : 0 < m) (e : S.marks = labels m x) :
    Same ((P ∘ quad x)^[j] ⁻¹' S.marks) τ ξ := by
  obtain ⟨G,a,u,p⟩ := h
  obtain ⟨H,b,w,q⟩ := v
  have fixed (X : Side S) : X.move (ClosedDeck.identity S.proj) = X :=
    Side.arc_ext (image_id X.arc)
  apply (u.same_iff w a b d (by norm_num) (by norm_num) (by norm_num) c pos e).mpr
  exact ⟨id,ClosedDeck.identity _,fixed _,fixed _,fun z hz => congrFun (p.trans q.symm) ⟨z,hz⟩⟩

public theorem Lane.record.ends (h : Lane.record l (P ∘ quad x)^[j] τ f)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) :
    (P ∘ quad x)^[j] (τ 0) = S.chart (Lane.source l) 0 ∧
    (P ∘ quad x)^[j] (τ 1) = S.chart (Lane.target l) 0 := by
  simpa only [project_iterate] using Lane.carries_ends (h.carries d)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
