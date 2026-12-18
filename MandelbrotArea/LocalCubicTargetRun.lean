module

public import MandelbrotArea.LocalCubicTargetProgression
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
# An early match or any fixed number of future repetitions
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Target
variable {w : ℕ → ℝ}

open Punctures Contacts
variable {α δ ε η : ℝ}

/-- A progression of N further visits within n/q iterates. Both coordinates
are estimated in the complex plane, relative to their initial moduli. -/
@[expose] public def Run (c : ℂ) (n q N : ℕ) (ε : ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ q*N*k ≤ n ∧
    ∀ l ≤ N, dist (critical (n+l*k) c) (critical n c) < ε*‖critical n c‖ ∧
      dist (dyn c (n+l*k)) (dyn c n) < ε*‖dyn c n‖

public lemma Flat.run (s : c ∉ attracting)
    (h : Flat c (critical n c) k (α*‖critical n c‖) B)
    (u : q*N*k ≤ n) (b : 1 ≤ B) (z : 2*(N:ℝ) ≤ B)
    (a : 0 < α) (e : α ≤ ε) (w : 2*(N:ℝ) < B*ε) :
    Run c n q N ε := by
  refine ⟨k,h.time,u,?_⟩
  intro l v
  have m : 2*(l:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 v
  obtain ⟨t,f⟩ := h.iterates b (m.trans z)
  have y := norm_pos_iff.mpr (no_short_of_out s n).nonzero
  have d := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have g := one_pos.trans_le b
  constructor
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*B by positivity)
    linarith only [t,mul_le_mul_of_nonneg_right (m.trans z) (mul_pos a d).le,
      mul_le_mul_of_nonneg_left e (mul_pos g d).le,mul_pos g (mul_pos a d)]
  apply lt_of_mul_lt_mul_left _ g.le
  linarith only [f,mul_lt_mul_of_pos_right (m.trans_lt w) y]

public lemma scale (N : ℕ) (e : 0 < ε) :
    ∃ B α : ℝ, 1 ≤ B ∧ 2*(N:ℝ) ≤ B ∧ 2*(N:ℝ) < B*ε ∧ 0 < α ∧ α ≤ 1/2 ∧
      α ≤ ε ∧ 16384*B*α ≤ ε := by
  let B := 1 + 2*(N:ℝ) + 2*N/ε
  have y : 0 ≤ 2*(N:ℝ)/ε := by positivity
  have b : 1 ≤ B := by unfold B; linarith only [y,Nat.cast_nonneg (α:=ℝ) N]
  have g := one_pos.trans_le b
  let α := min (1/2) (min ε (ε/(16384*B)))
  refine ⟨B,α,b,?_,?_,by unfold α; positivity,min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _),?_⟩
  · unfold B
    linarith only [y]
  · rw [← div_lt_iff₀ e]
    unfold B
    linarith only [Nat.cast_nonneg (α:=ℝ) N]
  exact (le_div_iff₀' (by positivity : 0 < 16384*B)).mp
    ((min_le_right _ _).trans (min_le_right _ _))

public theorem runs (s : c ∈ exceptional) (u : ¬Ample c) (p : 0 < δ)
    (a : 0 < A) (e : 0 < ε) (v : 0 < q) (z : 0 < N) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ gain c n →
      Initial c n q ε ∨ Run c n q N ε := by
  obtain ⟨B,α,b,t,w,d,f,l,j⟩ := scale N e
  filter_upwards [alternative s u p a (Nat.mul_pos v z) b d f j] with n h
  intro x y
  rcases h x y with ⟨i,g,r⟩|⟨k,U,F⟩
  · exact .inl ⟨i,(Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right q z)).trans g,r⟩
  exact .inr (F.run s.2 U b t d l w)

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
