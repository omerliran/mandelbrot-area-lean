module

public import MandelbrotArea.BackwardProtected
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
# A time-independent inverse disk for any first approach to the critical point
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

open Contraction.Carve Contraction.Carve.Clearance MandelbrotArea.Rigidity
open MandelbrotArea.Univalent.Cut

public lemma Clear.gap (u : Clear c z n (10^60*R)) (p : 0 < R) (l : i < n) :
    10^120*R^2 ≤ dist ((quad c)^[n-i] z) c := by
  obtain ⟨j,d⟩ := Nat.exists_eq_succ_of_ne_zero (show n-i ≠ 0 by omega)
  rw [d,iterate_succ_apply',dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
  linarith only [pow_le_pow_left₀ (by positivity) (u j (by omega)) 2]

public lemma along {S : Set ℂ} (u : Clear c z n (10^60*R)) (p : 0 < R) (s : NoShort c n)
    (t : ‖(quad c)^[n] z‖ < R) (k : z ∈ S) : Along c R n S := by
  intro i l f g v h d a m y
  obtain ⟨x,q,e⟩ := a (mem_image_of_mem ((quad c)^[n-i]) k)
  have r : f x ∈ ball 0 R := by
    rw [← h.solves _ q,e,← iterate_add_apply,Nat.add_sub_of_le l.le]
    exact mem_ball_zero_iff.mpr t
  obtain ⟨w,b,j⟩ := on_inner h.target h.base d r
  have w' := h.target.inj (ball_subset_ball (by norm_num : (1:ℝ)/64 ≤ 1) b) q j
  subst x
  have o := (mem_ball_zero_iff.mp b).le
  exact ⟨away h p o e l u,rim h p (s _ l) o (by rw [e]; exact u.gap p l) m y⟩

public theorem uniform_trace {S : Set ℂ} (u : Clear c z n (10^60*R)) (p : 0 < R)
    (s : NoShort c n) (k : IsPreconnected S) (m : z ∈ S)
    (a : MapsTo ((quad c)^[n]) S (ball 0 R)) :
    ∃ ψ, CentralInverse c n (128*R) ψ ∧ ∀ y ∈ S, ψ ((quad c)^[n] y) = y := by
  obtain ⟨f,g,h,b,d⟩ := full_along p (along u p s (mem_ball_zero_iff.mp (a m)) m) k a
  exact ⟨_,inverse_on_trace h p d b⟩

public theorem uniform (u : Clear c z n (10^60*R)) (p : 0 < R) (s : NoShort c n)
    (t : (quad c)^[n] z = w) (q : ‖w‖ < R) : Inverse c w z n (127*R) := by
  have a : MapsTo ((quad c)^[n]) {z} (ball 0 R) := by
    rintro _ rfl
    exact mem_ball_zero_iff.mpr (by rwa [t])
  obtain ⟨ψ,b,h⟩ := uniform_trace u p s isPreconnected_singleton rfl a
  let y := fun x : ℂ ↦ w+((127*R:ℝ):ℂ)*x
  have e : MapsTo y disk (ball 0 (128*R)) := by
    intro x m
    rw [mem_ball_zero_iff]
    unfold y
    refine (norm_add_le _ _).trans_lt ?_
    linarith only [q,inner (d := 127*R) (by positivity) m]
  have j : AnalyticOnNhd ℂ y disk := fun _ _ ↦
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  refine ⟨ψ ∘ y,⟨by positivity,fun x k ↦ (b.ana _ (e k)).comp (j _ k),
    fun _ k ↦ b.inv _ (e k)⟩,?_⟩
  simpa [y,← t] using h z rfl

end
end MandelbrotArea.Periods.Backward
