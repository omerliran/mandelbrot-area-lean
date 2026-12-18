module

public import MandelbrotArea.RescaleLabel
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
# Every fixed renormalization period divides late gains at bounded derivative if coverage fails
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contacts
variable {V : Set ℂ}

public theorem Two.labelled (h : Two c w n B i j l) (s : c ∈ exceptional) {H : ℝ}
    (v : Transported c w n H) (k : 1 ≤ K) (f : 4*price H K * 10000^2 < B^2)
    (a : 0 < r) (u : 2 ≤ K*r^2) (g : 64 < B^2*r)
    (d : ∀ i, ‖critical i c‖ < r → p ∣ i+1) :
    p ∣ l+1 ∧ p ∣ j+1 ∧ p ∣ n+1 := by
  have b : p ∣ j+1 := by
    apply d
    by_contra! m
    exact (h.terminal_small s v k f).not_ge
      (u.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le m 2) (zero_le_one.trans k)))
  have t : p ∣ l+1 := by
    apply d
    by_contra! m
    exact g.not_ge ((mul_le_mul_of_nonneg_left m (sq_nonneg _)).trans (h.at_critical s.1).1)
  refine ⟨t,b,?_⟩
  rw [← h.index,Nat.add_assoc]
  exact dvd_add b t

/-- Given a positive gain and a bound on the derivative at the original
parameter, the times of these gains eventually respect every fixed level,
unless the parameter is covered. -/
public theorem divides (s : InfiniteReturns c) (e : ¬ Ample c) (t : Level c p U V)
    (a : 0 < A) (v : 0 < δ) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ gain c n → p ∣ n+1 := by
  obtain ⟨K,k,h⟩ := aligned v
  obtain ⟨r,q,d⟩ := label_radius s t
  obtain ⟨T,u,l⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (eventually_ge_atTop (2/r^2))).exists
  have g := (div_le_iff₀ (by positivity : 0 < r^2)).mp l
  obtain ⟨B,b,j,i,m⟩ := ((eventually_ge_atTop (100000:ℝ)).and
    ((eventually_ge_atTop (2*K+1)).and
    ((eventually_gt_atTop (4*price (travelCost δ) T * 10000^2)).and
    (eventually_gt_atTop (64/r))))).exists
  have p : B ≤ B^2 := by nlinarith only [b]
  have z : 2*K+1 ≤ (2*B^2)^2 := j.trans (p.trans (by
    nlinarith only [p,b,sq_nonneg (B^2-1)]))
  have w := (div_lt_iff₀ q).mp (m.trans_le p)
  filter_upwards [h s.exceptional_mem e a b z] with n o
  intro x y
  obtain ⟨w',i',j',l',_,t',h'⟩ := o x y
  exact (h'.labelled s.exceptional_mem t' u (i.trans_le p) q g w d).2.2

public theorem residue_coverage (s : InfiniteReturns c) (t : Level c p U V)
    (a : 0 < A) (v : 0 < δ)
    (m : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ δ ≤ gain c n ∧ ¬p ∣ n+1) :
    Ample c := by
  by_contra e
  obtain ⟨_,⟨x,y,z⟩,h⟩ := (m.and_eventually (divides s e t a v)).exists
  exact z (h x y)

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
