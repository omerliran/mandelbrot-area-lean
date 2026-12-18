module

public import MandelbrotArea.BackwardBarrier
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
# Doubling the return time while decreasing the inverse radius by a controlled fraction
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

public theorem Tail.doubling (h : Tail c w z n m R) (l : m ≤ n) (j : n ≤ 2*m+1)
    (s : NoShort c n) (p : Clear c z n (a^2*R)) (a2 : 2 ≤ a) (e : ‖w‖ ≤ R/3) :
    Inverse c w z n (R*fraction a) := by
  classical
  by_cases v : ∃ i : ℕ, m ≤ i ∧ i < n ∧ dist (critical i c) w < R
  · obtain ⟨t,u,d⟩ := Nat.find_spec v
    have b : Tail c w z n (Nat.find v) R := h.next t u.le (by
      intro k y x
      exact not_lt.mp fun f ↦ Nat.find_min v x ⟨y,x.trans u,f⟩)
    exact b.barrier u (by omega) s p a2 e d
  have b := h.next l le_rfl (by exact fun k y x ↦ not_lt.mp fun f ↦ v ⟨k,y,x,f⟩)
  rw [Tail,Nat.sub_self,iterate_zero_apply] at b
  exact b.shrink (fraction_range a2).1 (fraction_range a2).2

public lemma Clear.suffix (p : Clear c z n r) (l : m ≤ n) :
    Clear c ((quad c)^[n-m] z) m r := by
  intro j v
  rw [← iterate_add_apply]
  exact p _ (by omega)

public theorem inverse (p : Clear c z n r) (s : NoShort c n) (u : 0 < r)
    (d : (quad c)^[n] z = w) (v : n < 2^l) (e : ‖w‖ ≤ scale r l/3) :
    Inverse c w z n (scale r l) := by
  induction l generalizing z n with
  | zero =>
    rw [pow_zero] at v
    have f : n = 0 := by omega
    subst n
    rw [iterate_zero_apply] at d
    subst z
    exact trivial_inverse w (scale_pos u 0)
  | succ l ih =>
    let m := min n (2^l-1)
    have a : m ≤ n := min_le_left _ _
    have y := pow_pos (by decide : 0 < (2:ℕ)) l
    have b : m < 2^l := (min_le_right _ _).trans_lt (by omega)
    have j : n ≤ 2*m+1 := by
      rw [pow_succ] at v
      unfold m
      omega
    have k : ‖w‖ ≤ scale r l/3 := e.trans (by gcongr; exact scale_le u _)
    have f : (quad c)^[m] ((quad c)^[n-m] z) = w := by
      rw [← iterate_add_apply,Nat.add_sub_of_le a,d]
    have h : Tail c w z n m (scale r l) := ih (p.suffix a) (s.weaken a) f b k
    rw [scale_step]
    exact h.doubling a j s (by rwa [scale_mul]) (by linarith) k

public theorem bound (p : Clear c z n r) (s : NoShort c n) (u : 0 < r) (m : 0 < n)
    (v : n < 2^l) (e : ‖(quad c)^[n] z‖ ≤ scale r l/3) :
    r ≤ 16*((l:ℝ)+1)^2 * ‖z‖ * ‖mulAt c z n‖ := by
  have h := (inverse p s u rfl v e).slope m
  unfold scale at h
  rw [div_le_iff₀ (by positivity)] at h
  convert h using 1
  ring

end
end MandelbrotArea.Periods.Backward
