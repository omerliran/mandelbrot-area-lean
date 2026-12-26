module

public import MandelbrotArea.LaneRecordBasic
import Mathlib.Tactic.NormNum

/-!
# Recording a capped run on the prescribed pair of lifted sides
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {L : ℝ → ℂ} {J : Set ℝ}
  {τ : C(I,ℂ)} {m j : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {l : Lane S × Bool}

public theorem CappedRun.record [Fintype Idx] (v : CappedRun S (P ∘ quad x)^[j] L J τ)
    (k : Lane.carries l ((projectPath x P)^[j] τ))
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : Cycles m x P) (e : S.marks = labels m x) :
    ∃ f, Lane.record l (P ∘ quad x)^[j] τ f := by
  have start := (project_iterate x P j τ 0).symm.trans (Lane.carries_ends k).1
  obtain ⟨X, Y, G, _, h, w⟩ :=
    v.witness (r := 1/4) c e d start (by norm_num) (by norm_num)
  have a := (w.project h d (by norm_num)).byEnds (by norm_num) (by norm_num)
  obtain ⟨g, deck, left, right⟩ := ByEnds.compare k a d (JoinedIn.refl a.horizontal.2.2)
  obtain ⟨f, back, inv⟩ := deck.inverse
  refine ⟨fun z : ↥disk => (G ∘ f) z, G ∘ f, h.predeck back, ?_, rfl⟩
  rw [← left, ← right]
  exact w.move deck (fun _ p => congrArg G (inv.1 (ball_subset_closedBall p)))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
