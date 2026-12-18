module

public import MandelbrotArea.RescaleCleared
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
# Two orbit minima before a fixed gain with bounded derivative
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

/-- A minimum taken looking backwards from time n, with a specified margin. -/
@[expose] public def SuffixMinimum (c : ℂ) (n : ℕ) (K : ℝ) (i : ℕ) : Prop :=
  i < n ∧ ∀ m, i < m → m < n → K*‖critical i c‖ ≤ ‖critical m c‖

/-- The two returns occur on the critical orbit. Their gaps, both initial
orbit segments, and the intervening iterates have simultaneous bounds. -/
public structure TwoMinima (c : ℂ) (n : ℕ) (K : ℝ) (i j l : ℕ) : Prop where
  positive : 0 < l
  index : j+1+l = n
  prior : gap i j < i
  shorter : l < gap i j
  step : Active c n (10^126*K^2) i j
  tail : Cleared c j l K

namespace TwoMinima
variable (h : TwoMinima c n K i j l)
include h

public lemma second (s : c ∉ attracting) (k : 1 ≤ K) : SuffixMinimum c n K j :=
  ⟨h.step.stop,fun _ a b ↦ h.tail.after s k a (b.trans_eq h.index.symm)⟩

public lemma near (s : c ∉ attracting) (k : 1 ≤ K) :
    32*(K*‖critical i c‖) ≤ ‖critical l c‖ :=
  (h.step.cleared (K:=K) le_rfl).before s k h.shorter

public lemma rises (k : 1 ≤ K) : K*‖critical i c‖ < ‖critical j c‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right
    (by linarith only [one_le_pow₀ k (n:=2)] : K^2 ≤ 10^126*K^2) (sq_nonneg _)).trans_lt
      h.step.grow

public theorem first (s : c ∉ attracting) (k : 1 ≤ K) : SuffixMinimum c n K i := by
  refine ⟨h.step.lt.trans h.step.stop,?_⟩
  intro m a b
  rcases lt_trichotomy m j with v|rfl|v
  · exact (h.step.cleared (K:=K) le_rfl).after s k a (by unfold gap; omega)
  · exact (h.rises k).le
  exact (h.rises k).le.trans ((le_mul_of_one_le_left (norm_nonneg _) k).trans
    ((h.second s k).2 m v b))

end TwoMinima

open Rigidity Schottky Contacts

public theorem two_minima (s : c ∈ exceptional) (f : ¬Ample c)
    (a : 0 < A) (p : 0 < δ) (k : 1 ≤ K) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ gain c n →
      ∃ i j l, TwoMinima c n K i j l := by
  obtain ⟨D,d,h⟩ := aligned p
  let M := 10^126*K^2
  have y : 144 ≤ M := by unfold M; linarith only [one_le_pow₀ k (n:=2)]
  obtain ⟨B,b,v,m,e⟩ := ((eventually_ge_atTop (100000:ℝ)).and
    ((eventually_ge_atTop (2*D+1)).and
    ((eventually_gt_atTop (threshold (travelCost δ) M)).and
    (eventually_ge_atTop (price (travelCost δ) M))))).exists
  have u : B ≤ 2*B^2 := by nlinarith only [b]
  have r : 2*D+1 ≤ (2*B^2)^2 := v.trans (u.trans (by nlinarith only [u,b]))
  filter_upwards [h s f a b r] with n q
  intro j' g
  obtain ⟨w,i,j,l,_,t,o⟩ := q j' g
  exact ⟨i,j,l,o.pos,o.index,o.step.prior,o.short,
    realized s y (m.trans_le u) t o.step.toJump,o.cleared t k (e.trans u)⟩

public theorem suffix_coverage (s : c ∈ exceptional) (a : 0 < A) (p : 0 < δ) (k : 1 ≤ K)
    (v : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ δ ≤ gain c n ∧
      ∀ i j, SuffixMinimum c n K i → SuffixMinimum c n K j → i < j →
        ‖dyn c (j+1)‖ < K * ‖dyn c (i+1)‖) :
    Ample c := by
  by_contra f
  obtain ⟨_,⟨x,y,b⟩,z⟩ := (v.and_eventually (two_minima s f a p k)).exists
  obtain ⟨i,j,l,h⟩ := z x y
  have t : K ≤ 10^126*K^2 := by nlinarith only [k]
  exact (b i j (h.first s.2 k) (h.second s.2 k) h.step.lt).not_ge
    ((mul_le_mul_of_nonneg_right t (norm_nonneg _)).trans h.step.expand)

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
