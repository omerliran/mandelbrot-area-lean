module

public import MandelbrotArea.RescaleCount
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Hierarchies at the original parameter in the absence of coverage
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Schottky Contacts Cluster

public theorem trace_bunch (p : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ B : ℝ, 144 ≤ B → ∀ k : ℕ, ∃ q : ℕ,
      ∀ {c : ℂ} {H : ↑components}, c ∈ exceptional → Gap c H δ →
        ¬Trace c (period H-1) K B k → Bunch c H (δ/2) q := by
  obtain ⟨K,u,h⟩ := bounded_marks (Contacts.ratio δ)
  refine ⟨K,u,fun B b k ↦ ?_⟩
  obtain ⟨q,t⟩ := h B b k
  refine ⟨q,?_⟩
  intro c H s d e
  obtain ⟨R,D,v,l,m,r,f,g⟩ := d.core p s.2
  exact bunch_of_few d.1 (t s v l m r f g e) (center_dist_pos s.2 H) (half_pos p)

/-- A sufficient criterion using only orbit information at c and
the gaps to earlier centers, with no per-center dynamical tests. -/
public theorem trace_coverage (p : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ}, c ∈ exceptional → ∀ {A B : ℝ}, 0 < A → 144 ≤ B →
      ∀ k : ℕ, (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ δ ≤ gain c n ∧
        ¬Trace c n K B k) → Ample c := by
  obtain ⟨K,u,h⟩ := trace_bunch p
  refine ⟨K,u,?_⟩
  intro c s A B a b k t
  obtain ⟨q,g⟩ := h B b k
  apply equal_coverage s.2 q (half_pos p) a
  refine t.mono ?_
  rintro n ⟨d,l,f⟩
  obtain ⟨y,m⟩ := gap_at_gain s.2 (p.trans_le l)
  exact ⟨closest c n,by omega,g s (m.weaken l) (by rwa [y,Nat.add_sub_cancel]),by rwa [y]⟩

/-- All prescribed hierarchies occur at the original parameter,
conditionally on a bounded derivative and a fixed gain. -/
public theorem forced (p : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ {A B : ℝ}, 0 < A → 144 ≤ B → ∀ k : ℕ,
        ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ gain c n → Trace c n K B k := by
  obtain ⟨K,u,h⟩ := trace_coverage p
  refine ⟨K,u,?_⟩
  intro c s d A B a b k
  by_contra! v
  exact d (h s a b k v)

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
