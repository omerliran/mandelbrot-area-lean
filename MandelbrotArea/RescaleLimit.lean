module

public import MandelbrotArea.RescaleClearance
public import MandelbrotArea.ContactCoverageTest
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
# Consequences for small preimages, derivative growth and parameter gains
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Ramified Landing FullPull Contacts Cluster

/-- A bounded terminal derivative on arbitrarily large branches is
incompatible with the absence of small comparable preimages. -/
public theorem no_slow (h : Missing c) (a : 0 < A) :
    ∃ T : ℝ, 0 < T ∧ ∀ {B d : ℝ} {n q : ℕ}, T ≤ B → d ≤ 10000^2 →
      Branch c n q B d → A < ‖dyn c (q+1)‖ := by
  by_contra! f
  apply h
  refine ⟨32*A+1,1,by positivity,le_rfl,?_⟩
  intro r p
  obtain ⟨B,d,n,q,t,m,l,u⟩ := f (10000^2/r^2) (by positivity)
  obtain ⟨z,e,v⟩ := l.slow u
  refine ⟨q+1,Nat.succ_pos _,z,?_,v⟩
  by_contra! b
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le b 2)
    (by linarith only [l.large] : 0 ≤ B)
  linarith only [e,m,w,(div_le_iff₀ (by positivity : 0 < r^2)).mp t]

public lemma late (s : InfiniteReturns c) (N : ℕ) :
    ∀ᶠ B : ℝ in atTop, ∀ i ∈ Finset.range N, 60000 < B*‖critical i c‖ := by
  apply (Finset.eventually_all _).mpr
  intro i _
  exact (eventually_gt_atTop (60000/‖critical i c‖)).mono fun _ w ↦
    (div_lt_iff₀ (norm_pos_iff.mpr (s.no_center i))).mp w

/-- A sufficiently large transition on the original orbit either uses
a fast critical derivative or has very little gain in parameter space. -/
public theorem low_gain (s : InfiniteReturns c) (u : ¬Ample c) (a : 0 < A) (p : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∀ {B d : ℝ} {n q : ℕ}, T ≤ B → B*‖critical q c‖ ≤ 60000 →
      Branch c n q B d → ‖dyn c (q+1)‖ ≤ A → gain c q < δ := by
  obtain ⟨K,k,m⟩ := Contacts.necessary p
  obtain ⟨N,l⟩ := eventually_atTop.1 (m s.exceptional_mem.2 u a)
  obtain ⟨T,t,b⟩ := ((late s N).and (eventually_gt_atTop (23*K*A))).exists
  have y : 0 < K := one_pos.trans_le k
  refine ⟨T,lt_trans (by positivity) b,?_⟩
  intro B d n q g z h e
  have w : N ≤ q := by
    by_contra! j
    exact (t q (Finset.mem_range.mpr j)).not_ge
      ((mul_le_mul_of_nonneg_right g (norm_nonneg _)).trans z)
  by_contra! j
  obtain ⟨o,f⟩ := gap_at_gain s.exceptional_mem.2 (p.trans_le j)
  apply l (q+1) (by omega) e _ (closest c q) o (f.weaken j)
  rw [Nat.add_sub_cancel]
  intro i x
  have m' := h.deep (no_short s n) x e
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 23*A)
  linarith only [m',mul_le_mul_of_nonneg_right (b.le.trans g) (norm_nonneg (critical q c))]

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
