module

public import MandelbrotArea.PhysicalSheetBasic

/-!
# Uniqueness of a physical lift away from the marks

The critical point is marked and the pushed map preserves the marks.
Thus the sign choice at each quadratic step is constant, and agreement
at the given point determines it.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ}

public theorem push_unique {A : Type} [TopologicalSpace A] {K : Set A} {f g : A → ℂ}
    (h : Cycles m x P) (j : ℕ) (k : IsPreconnected K) (u : ContinuousOn f K)
    (v : ContinuousOn g K)
    (e : ∀ t ∈ K, (P ∘ quad x)^[j] (f t) = (P ∘ quad x)^[j] (g t))
    (a : ∀ t ∈ K, (P ∘ quad x)^[j] (g t) ∉ labels m x)
    {s : A} (b : s ∈ K) (l : f s = g s) : EqOn f g K := by
  induction j generalizing f g with
  | zero => exact fun t i => e t i
  | succ j ih =>
    have c : Continuous (P ∘ quad x) := push_cont x P 1
    have step : EqOn ((P ∘ quad x) ∘ f) ((P ∘ quad x) ∘ g) K :=
      ih (c.comp_continuousOn u) (c.comp_continuousOn v) e a (congrArg (P ∘ quad x) l)
    have ne (t : A) (i : t ∈ K) : g t ≠ 0 := by
      intro z
      apply a t i
      rw [z]
      exact h.maps.iterate (j+1) ⟨0,Nat.zero_le _,rfl⟩
    rcases pushed_sign k u v (fun _ i => step i) ne with q | q
    · exact q
    exact (ne s b (neg_eq_self.mp ((q b).symm.trans l))).elim

end MandelbrotArea.Periods.Renorm.Coverage.Surface
