module

public import MandelbrotArea.RescaleHalf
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
# Complementary positions of all short returns that obstruct coverage
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contacts

namespace TwoMinima
variable (h : TwoMinima c n K i j l)
include h

public lemma restrict_time (s : c ∉ attracting) (k : 1 ≤ K)
    (r : R ≤ ‖critical i c‖) (a : m < n) (v : ‖critical m c‖ < R) : m < i := by
  by_contra! e
  rcases e.eq_or_lt with u|u
  · exact v.not_ge (u ▸ r)
  exact v.not_ge ((r.trans (le_mul_of_one_le_left (norm_nonneg _) k)).trans
    ((h.first s k).2 m u a))

public theorem middle (s : c ∉ attracting) (k : 1 ≤ K) (t : 1 ≤ T)
    (r : reachCost T*‖critical n c‖ ≤ ‖critical i c‖)
    (u : Folds.Encounter c c n (T*‖critical n c‖) m) :
    m < i ∧ n < i+m+1 := by
  obtain ⟨p,b,e,v⟩ := accompanied s t u
  have w := h.restrict_time s k r b v
  have l : T ≤ reachCost T := by linarith only [reachCost_large t]
  exact ⟨h.restrict_time s k ((mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans r)
    u.early.1 u.early.2,by omega⟩

end TwoMinima

/-- Every fixed number of distinct short-scale encounters is forced
into the interval between the first minimum and its reflected time. -/
public theorem middle_times (p : 0 < δ) (m : ℕ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {A : ℝ}, c ∈ exceptional → ¬Ample c → 1 ≤ A →
      ∀ᶠ n in atTop, Low c A (n+1) → δ ≤ gain c n →
        ∃ (i j l : ℕ) (J : Finset ℕ), m < J.card ∧
          (∀ h ∈ J, Folds.Encounter c c n (T*‖critical n c‖) h ∧ h < i ∧ n < i+h+1) ∧
          ∃ K : ℝ, 1 ≤ K ∧ TwoMinima c n K i j l ∧
            reachCost T*‖critical n c‖ ≤ ‖critical i c‖ := by
  obtain ⟨T,t,u⟩ := folds p m
  refine ⟨T,t,?_⟩
  intro c A s e a
  have o := one_pos.trans_le a
  obtain ⟨K,k,f,v⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (1536*A)).and
      (eventually_ge_atTop (A*reachCost T)))).exists
  filter_upwards [u s.2 e o,two_minima s e o p k] with n y z
  intro r d
  obtain ⟨J,b,g⟩ := y r.bounded d
  obtain ⟨i,j,l,h⟩ := z r.bounded d
  have w := h.deep s.2 k a (by nlinarith only [f,k]) r
  have y' : reachCost T*‖critical n c‖ ≤ ‖critical i c‖ := by
    apply le_of_mul_le_mul_left _ o
    linarith only [w,mul_le_mul_of_nonneg_right v (norm_nonneg (critical n c))]
  exact ⟨i,j,l,J,b,fun b u ↦ ⟨g b u,h.middle s.2 k t y' (g b u)⟩,K,k,h,y'⟩

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
