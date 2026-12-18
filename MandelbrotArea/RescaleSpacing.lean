module

public import MandelbrotArea.RescalePattern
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
# A hierarchy forced by two close centers of equal period
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b M K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Rigidity Schottky

/-- The size of an excluded parameter disk, measured in units of the
distance to another center of the same period. -/
@[expose] public def factor (B : ℝ) (k : ℕ) : ℝ :=
  10^8 * (16 * (48 * length B k^2))

public lemma factor_one (b : 144 ≤ B) (k : ℕ) : 1 ≤ factor B k := by
  unfold factor
  linarith only [one_le_pow₀ (length_one b k) (n:=2)]

public theorem spacing (b : 144 ≤ B) (h : Nearest c n r)
    (s : ¬Pattern c n B k) : Spaced c n (factor B k) := by
  intro x p e
  obtain ⟨y,u,v⟩ := h.attains
  refine ⟨y,u,?_⟩
  rw [v]
  by_contra! z
  have l := length_one b k
  refine s (produces h b k (A:=48*length B k^2)
    (by linarith only [one_le_pow₀ l (n:=2)]) (by nlinarith) le_rfl ?_)
  intro j
  have d : 0 < 16*(48*length B k^2) := by positivity
  have m : x ∈ ball c (safe r/(16*(48*length B k^2))) := by
    rw [mem_ball,lt_div_iff₀ d,safe,lt_div_iff₀ (by norm_num)]
    unfold factor at z
    linarith only [z]
  exact e (j m (mem_ball_self (div_pos (safe_pos h.positive) d))
    (p.trans (h.first.hit.symm.trans (critical_eq _ _))))

/-- Transfer the dynamical hierarchy to any pair of nearby parameter
centers. No condition is put on longer periods. -/
public theorem close_pair (o : 0 < R) (w : clear c R n) (u : critical n c = 0)
    (z : critical n a = 0) (e : a ≠ c) (b : 144 ≤ B)
    (p : Preimages.cost (factor B k)*dist a c < R) : Pattern c n B k := by
  by_contra y
  have t : 0 < n := by
    by_contra! d
    rw [Nat.eq_zero_of_le_zero d] at u z
    exact e (z.trans u.symm)
  have h : FirstHit c n := ⟨u,w _ (mem_ball_self o)⟩
  obtain ⟨H,rfl,v⟩ := Sublevel.exact_center h
  obtain ⟨r,h'⟩ := nearest_exists h t (by
    have j := before H (Dirichlet.center_in H)
    rwa [v,Nat.add_sub_cancel] at j)
  have g := Preimages.compare (H:=H) (b:=a) (B:=factor B k) o
  rw [v,Nat.add_sub_cancel] at g
  exact p.not_ge (g w z e (factor_one b k) (spacing b h' y))

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
