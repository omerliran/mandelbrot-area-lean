module

public import MandelbrotArea.SurgeryInducedCharge
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A lower bound in the number of induced iterates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Induced

open scoped ComplexConjugate
open Visits

variable {T W D : Set ℂ} {q p : ℕ} {F G : ℂ → ℂ}

namespace Track
variable (h₀ : Track c q S W n) (P : Coordinates (quad c '' S))
include h₀

open Optimal Real

omit h₀ in
public lemma nearest (n : ℕ) (u : 0 < i) :
    ∃ k < i, ∀ l < i,
      P.sep (critical (k*q) c) (critical (n*q) c) ≤
        P.sep (critical (l*q) c) (critical (n*q) c) := by
  obtain ⟨k,l,h⟩ := (Finset.range i).exists_min_image
    (fun k ↦ P.sep (critical (k*q) c) (critical (n*q) c)) ⟨0,Finset.mem_range.mpr u⟩
  exact ⟨k,Finset.mem_range.mp l,fun _ w ↦ h _ (Finset.mem_range.mpr w)⟩

public theorem first (p : 0 < n)
    (a : ∀ i < n, 1 ≤ ((i:ℝ)+1)^Optimal.exponent * theta P c q i)
    (d : ((n:ℝ)+1)^Optimal.exponent * theta P c q n < 1) : False := by
  obtain ⟨j,t,v⟩ := nearest P n p
  let r := P.sep (critical (j*q) c) (critical (n*q) c)
  have k : 0 < r := by
    apply P.distinct (h₀.inside j t.le) (h₀.inside n le_rfl)
    intro e
    have y : (j:ℝ)+1 ≤ n+1 := by exact_mod_cast Nat.add_le_add_right t.le 1
    exact d.not_ge ((a _ t).trans (mul_le_mul
      (Real.rpow_le_rpow (by positivity) y Optimal.exponent_pos.le) (h₀.same P t e)
      (theta_nonneg _ _ _ _) (by positivity)))
  obtain ⟨i,w,f⟩ := nearest P n (Nat.sub_pos_of_lt t)
  have u := w.trans_le (Nat.sub_le _ _)
  let R := P.sep (critical (i*q) c) (critical (n*q) c)
  have b : 0 < R := k.trans_le (v i u)
  have e := h₀.charge P u k (fun l h ↦ v l (h.trans_le (Nat.sub_le _ _))) (a i u) d
  have g := h₀.charge P t b f (a j t) d
  have l : (i:ℝ)+1 + (j+1) ≤ n+1 := by
    exact_mod_cast (show i+1+(j+1) ≤ n+1 by omega)
  have m := mul_le_mul_of_nonneg_right l (add_pos
    (rpow_pos_of_pos k Optimal.share) (rpow_pos_of_pos b Optimal.share)).le
  unfold r R at *
  linarith only [e,g,m]

/-- The lower bound depends only on the number of induced iterates. -/
public theorem bound : 1 ≤ ((n:ℝ)+1)^Optimal.exponent * theta P c q n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl|u
    · simp [theta,dyn,orbit,critical,(P.positive h₀.initial).ne']
    exact le_of_not_gt (h₀.first P u (fun i l ↦ ih i l (h₀.weaken l.le)))

end Track
end Induced

end
end MandelbrotArea.Periods.Surgery
