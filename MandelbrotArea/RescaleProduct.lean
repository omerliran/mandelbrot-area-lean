module

public import MandelbrotArea.RescaleLimit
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
# A criterion using the derivative and the smallest earlier critical value
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Ramified Landing FullPull Contacts Cluster

/-- The transitions yield large derivative products at arbitrarily
close critical returns. Every conclusion is at the parameter c. -/
public theorem products (s : InfiniteReturns c) (u : ¬Ample c)
    (a : 0 < A) (p : 0 < δ)
    (m : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ δ ≤ gain c n)
    (r : 0 < R) (t : 0 < T) (e : 0 < ε) :
    ∃ᶠ q in atTop, ‖critical q c‖ < R ∧
      (∀ i < q, T < ‖critical i c‖ * ‖dyn c q‖) ∧
      (‖dyn c (q+1)‖ ≤ T → gain c q < ε ∧ ¬Missing c) := by
  obtain ⟨K,_,f⟩ := forced p
  obtain ⟨C,_,g⟩ := low_gain s u t e
  obtain ⟨L,h⟩ : ∃ L : ℝ, Missing c → ∀ {B d : ℝ} {n q : ℕ}, L ≤ B → d ≤ 10000^2 →
      Branch c n q B d → T < ‖dyn c (q+1)‖ := by
    by_cases j : Missing c
    · obtain ⟨L,_,h⟩ := no_slow j t
      exact ⟨L,fun _ ↦ h⟩
    exact ⟨0,fun d ↦ (j d).elim⟩
  apply frequently_atTop.mpr
  intro N
  obtain ⟨B,b,j,z,d,o,k⟩ := ((eventually_ge_atTop (144 : ℝ)).and
    ((eventually_ge_atTop C).and ((eventually_ge_atTop L).and
    ((eventually_gt_atTop (60000/R)).and ((eventually_ge_atTop (46*T)).and
    (late s N)))))).exists
  obtain ⟨n,⟨v,l⟩,w⟩ := (m.and_eventually (f s.exceptional_mem u a b 1)).exists
  obtain ⟨x,U,_,Q,_,J⟩ := w v l
  have y := J 0 Nat.zero_lt_one
  let q := gap (U 1) (U 0)
  have F : B * ‖critical q c‖ ≤ 60000 := y.ret.trans (by
    linarith only [Q _ y.stop])
  have P : 0 < B := by linarith only [b]
  have G : N ≤ q := by
    by_contra! V
    exact (k q (Finset.mem_range.mpr V)).not_ge F
  refine ⟨q,G,?_,?_,?_⟩
  · exact lt_of_mul_lt_mul_left (F.trans_lt ((div_lt_iff₀ r).mp d)) P.le
  · intro i i'
    have O := y.scale.separation (no_short s _) i'
    change 46*T ≤ _ at o
    change B < 46 * ‖critical i c‖ * ‖dyn c q‖ at O
    linarith only [o,O]
  · intro i
    refine ⟨g j F y.scale i,fun E ↦ ?_⟩
    exact (h E z (pow_le_pow_left₀ (norm_nonneg _) (Q _ (y.lt.trans y.stop)) 2)
      y.scale).not_ge i

/-- A uniform bound for the derivative times the minimum of the
earlier moduli is needed only near zero. -/
public theorem product_coverage (s : InfiniteReturns c) (a : 0 < A) (p : 0 < δ)
    (m : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ δ ≤ gain c n)
    (r : 0 < R) (t : 0 < T)
    (h : ∀ᶠ q in atTop, ‖critical q c‖ < R →
      ∃ i < q, ‖critical i c‖ * ‖dyn c q‖ ≤ T) : Ample c := by
  by_contra u
  obtain ⟨_,⟨w,g,_⟩,e⟩ := ((products s u a p m r t p).and_eventually h).exists
  obtain ⟨i,l,v⟩ := e w
  exact (g i l).not_ge v

/-- In the absence of small slow preimages, the critical derivative
along the earlier returns must itself be unbounded. -/
public theorem fast (s : InfiniteReturns c) (u : ¬Ample c) (a : 0 < A) (p : 0 < δ)
    (m : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ δ ≤ gain c n)
    (h : Missing c) (r : 0 < R) (t : 0 < T) :
    ∃ᶠ q in atTop, ‖critical q c‖ < R ∧ T < ‖dyn c (q+1)‖ ∧
      ∀ i < q, T < ‖critical i c‖ * ‖dyn c q‖ := by
  exact (products s u a p m r t p).mono fun _ ⟨g,f,w⟩ ↦
    ⟨g,lt_of_not_ge (fun z ↦ (w z).2 h),f⟩

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
