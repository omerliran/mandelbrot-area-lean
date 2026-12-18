module

public import MandelbrotArea.RescaleMarginBlock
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
# Coverage from changes anywhere in a fixed window about a derivative record
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contacts

/-- A fixed finite window can now extend to either side of the
record. The number of indices on each side can be chosen separately. -/
public theorem record_window (s : c ∈ exceptional) (y : ¬Ample c)
    (p : 1 ≤ A) (v : 0 < δ) (m k : ℕ) :
    ∀ᶠ n in atTop, Low c A n → ∀ i, n ≤ i+m → i ≤ n+k → gain c i < δ := by
  have h : ∀ᶠ n : ℕ in atTop,
      ∀ j ∈ Finset.range (m+1), Low c A (n+j+1) → gain c n < δ := by
    apply (Finset.eventually_all _).mpr
    intro j _
    filter_upwards [Margins.backward s y j p v] with n f l
    rw [gain,sub_lt_iff_lt_add,div_lt_iff₀ (proximity_pos s.2 _),add_comm δ]
    exact (f l).trans_le (mul_le_mul_of_nonneg_left (proximity_mono c (by omega)) (by positivity))
  obtain ⟨N,t⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (N+m),quiet s y p v k] with n r g
  intro u i a b
  rcases le_or_gt n i with q|q
  · have w := g u (i-n) (by omega)
    rwa [show n+(i-n)=i by omega] at w
  have f := t i (by omega) (n-i-1) (Finset.mem_range.mpr (by omega))
  rw [show i+(n-i-1)+1=n by omega] at f
  exact f u

public theorem window_coverage (s : c ∈ exceptional) (p : 1 ≤ A) (v : 0 < δ) (m k : ℕ)
    (u : ∃ᶠ n in atTop, Low c A n ∧ ∃ i, n ≤ i+m ∧ i ≤ n+k ∧ δ ≤ gain c i) :
    Ample c := by
  by_contra g
  obtain ⟨_,⟨a,i,j,l,w⟩,h⟩ := (u.and_eventually (record_window s g p v m k)).exists
  exact w.not_gt (h a i j l)

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
