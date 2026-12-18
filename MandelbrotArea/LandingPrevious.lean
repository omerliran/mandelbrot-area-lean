module

public import MandelbrotArea.LandingSlope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# The most recent visit to a wider disk
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}

@[expose] public def size (c : ℂ) (j : ℕ) := ‖(quad c)^[j] 0‖

public lemma size_pos (s : InfiniteReturns c) (a : 0 < q) : 0 < size c q := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  rw [size,zero_start]
  have k := s.nonzero (n+1)
  rw [dyn_succ] at k
  exact norm_pos_iff.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul k))

public structure Previous (c : ℂ) (k q : ℕ) (R : ℝ) : Prop where
  lt : k < q
  start : size c k ≤ 10^60*R
  endpt : size c q < R
  between : ∀ i, k < i → i < q → 10^60*R < size c i

public lemma previous (a : 0 < q) (p : size c q < R) :
    ∃ k, Previous c k q R := by
  classical
  have b : 0 < R := (norm_nonneg _).trans_lt p
  let P (i : ℕ) := size c i ≤ 10^60*R
  let k := Nat.findGreatest P (q-1)
  have m : P 0 := by simp [P,size];positivity
  have h : k ≤ q-1 := Nat.findGreatest_le _
  exact ⟨k,by omega,Nat.findGreatest_spec (Nat.zero_le _) m,p,
    fun i u d ↦ lt_of_not_ge (Nat.findGreatest_is_greatest u (by omega))⟩

public lemma orbit_add (c : ℂ) (k : ℕ) :
    quad c ((quad c)^[k] 0) = (quad c)^[k] c := by
  rw [← iterate_succ_apply' (quad c),zero_start,critical_eq]

public lemma Previous.passage (h : Previous c k q R) (e : q = m+k+1) :
    Passage c ((quad c)^[k] 0) m R := by
  refine ⟨(norm_nonneg _).trans_lt h.endpt,h.start,?_,?_⟩
  · intro i d
    rw [← iterate_succ_apply' (quad c),← iterate_add_apply]
    exact (h.between (i+(k+1)) (by omega) (by omega)).le
  rw [← iterate_succ_apply' (quad c),← iterate_add_apply,show m+(k+1) = q by omega]
  exact h.endpt

public lemma ratio (s : InfiniteReturns c) (e : q = m+k+1) :
    ‖dyn c q‖ / ‖dyn c k‖ =
      2 * size c q * ‖mulAt c (quad c ((quad c)^[k] 0)) m‖ := by
  rw [orbit_add,div_eq_iff (norm_pos_iff.mpr (s.nonzero k)).ne',e,size,zero_start,
    dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  have y : dyn c (m+k) = mulAt c ((quad c)^[k] c) m * dyn c k :=
    NeutralCycle.weight_add c c m k
  rw [y,norm_mul]
  ring

end Landing

end
end MandelbrotArea.Periods.Ramified
