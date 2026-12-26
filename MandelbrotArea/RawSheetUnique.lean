module

public import MandelbrotArea.RawSheetBasic

/-!
# Uniqueness of lifts through a raw iterate away from the branch values
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {X : Type} [TopologicalSpace X] {A : Set X} {f h : X → ℂ} {v : X}

public theorem raw_unique (n : ℕ) (k : IsPreconnected A) (c : ContinuousOn f A)
    (d : ContinuousOn h A)
    (e : ∀ t ∈ A, (quad x)^[n] (f t) = (quad x)^[n] (h t))
    (m : ∀ t ∈ A, h t ∉ rawBad x n) (u : v ∈ A) (w : f v = h v) :
    EqOn f h A := by
  induction n generalizing f h with
  | zero => exact fun t i => e t i
  | succ n ih =>
    have q : Continuous (quad x) := (continuous_id.pow 2).add continuous_const
    have off (t : X) (i : t ∈ A) : quad x (h t) ∉ rawBad x n :=
      fun r => m t i (rawPost_mono x (Nat.le_succ n) r)
    have step : EqOn (quad x ∘ f) (quad x ∘ h) A :=
      ih (q.comp_continuousOn c) (q.comp_continuousOn d) e off (congrArg (quad x) w)
    have ne (t : X) (i : t ∈ A) : h t ≠ 0 := by
      intro z
      apply m t i
      rw [z]
      exact ⟨n+1, ⟨Nat.succ_pos n, le_rfl⟩, rfl⟩
    rcases pushed_sign (P := Homeomorph.refl ℂ) (x := x) k c d
        (fun _ i => step i) ne with g | g
    · exact g
    exact (ne v u (neg_eq_self.mp ((g u).symm.trans w))).elim

end MandelbrotArea.Periods.Renorm.Coverage.Surface
