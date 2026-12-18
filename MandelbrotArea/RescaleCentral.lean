module

public import MandelbrotArea.RescaleHole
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
# Univalence on the disk whose radius is a critical orbit value squared
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contacts
variable {H : ℝ}

@[expose] public def allowance : ℝ := 64*(localCost 1 1 * localCost 1 1)

public lemma allowance_large : 64 ≤ allowance := by
  unfold allowance
  have a := localCost_one le_rfl 1
  linarith only [one_le_mul_of_one_le_of_one_le a a]

/-- A disk with a single terminal zero and no earlier zero has a
univalent subdisk of uniform relative size. -/
public lemma single_zero (s : c ∉ attracting) (p : 0 < d)
    (z : (quad c)^[q] y = 0) (e : dist y c ≤ d)
    (u : ∀ h ≤ q, ∀ t, (quad c)^[h] t = 0 → dist t c < allowance*d →
      h = q ∧ t = y) :
    InjOn ((quad c)^[q]) (ball c d) := by
  classical
  have v := gap_clear c q
  have j : c ∈ ball c (proximity c q) := mem_ball_self (proximity_pos s q)
  obtain ⟨g,m,r⟩ := Punctures.extend v j (Nat.le_succ q) z
  have h : Punctures.Landing c y q := r ▸ at_depth
    (fun x a i t ↦ v x a i (t.trans_le (Nat.le_succ q))) j m
  let R := allowance*d/2
  have l : 32*d ≤ R := by
    unfold R; linarith only [mul_le_mul_of_nonneg_right allowance_large p.le]
  have b : 0 < R := by linarith only [p,l]
  have g (t) (k : t ∈ ball y R) : dist t c < allowance*d :=
    lt_of_le_of_lt (dist_triangle _ y _) (by
      have := mem_ball.mp k
      unfold R at l this
      linarith only [this,l,p,e])
  have a : Punctures.Guard c q R 1 y := by
    refine ⟨fun i l t k f ↦ l.ne (u i l.le t f (g _ k)).1,{y},by simp,?_⟩
    exact fun t k f ↦ Finset.mem_singleton.mpr (u q le_rfl t f (g _ k)).2
  apply (h.segment b a h.start (show dist y c ≤ R/4 by linarith only [l,e,p])).mono
  apply ball_subset_ball
  have n := one_pos.trans_le (localCost_one le_rfl 1)
  rw [le_div_iff₀ (by positivity)]
  unfold R allowance
  linarith only [mul_nonneg p.le (sq_nonneg (localCost 1 1))]

public theorem Transported.branch (h : Transported c w n H) (s : c ∉ attracting)
    (k : 32 ≤ K) (b : price H (allowance*K) < B)
    (a : Jump c w n B i j) : Branch c n (gap i j) K (sqsize c c i) := by
  have o : 0 < K := by linarith only [k]
  have g : K ≤ allowance*K := by
    linarith only [mul_le_mul_of_nonneg_right allowance_large o.le,k]
  obtain ⟨y,z,t,u⟩ := h.inner (by linarith only [k,g]) b a
  have p := (mul_le_mul_of_nonneg_right g (dist_nonneg (x:=y) (y:=c))).trans_lt t
  have e := (mul_nonneg o.le dist_nonneg).trans_lt p
  refine ⟨e,k,a.scale.short,single_zero s (mul_pos o e) z ?_ ?_,y,z,p⟩
  · have r := dist_nonneg (x:=y) (y:=c)
    linarith only [p,k,e,r,mul_le_mul_of_nonneg_right k r,mul_le_mul_of_nonneg_right k e.le]
  rw [← mul_assoc]
  exact u

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
