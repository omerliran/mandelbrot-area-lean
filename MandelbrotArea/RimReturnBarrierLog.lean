module

public import MandelbrotArea.RimReturnBarrier
public import MandelbrotArea.CuspSeparation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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
# A logarithmic estimate for nearby preimages of a fast return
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
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Barrier

public theorem logarithmic (l : 0 < n) (h : 0 < r) (e : y ≠ c)
    (k : (quad c)^[m] y = 0)
    (u : ∀ j ≤ m+n, ∀ z ∈ ball c r, (quad c)^[j] z ≠ 0) :
    r*‖dyn c n‖ ≤ 1056*dist (critical n c) c *
      (|Real.log (dist (critical n c) c/dist y c)| + 12) := by
  let H := fun z ↦ ((quad c)^[n] z-c)/(y-c)
  have a : AnalyticOnNhd ℂ H (ball c r) :=
    fun z _ ↦ ((Envelope.entire c n).analyticAt z |>.sub analyticAt_const).div_const
  have b := sub_ne_zero.mpr e
  have o : ∀ z ∈ ball c r, H z ≠ 0 :=
    fun z w ↦ div_ne_zero (sub_ne_zero.mpr (zero_test l (fun i g ↦ u i (by omega) z w))) b
  have v : ∀ z ∈ ball c r, H z ≠ 1 := by
    intro z w i
    have g : (quad c)^[n] z = y := sub_left_inj.mp ((div_eq_one_iff_eq b).mp i)
    apply u (m+n) le_rfl z w
    rw [iterate_add_apply,g,k]
  have p := schottky a h o v
  have t : deriv H c = dyn c n / (y-c) :=
    (((state c c n).2.sub_const c).div_const (y-c)).deriv
  have w : ‖H c‖ = dist (critical n c) c / dist y c := by
    unfold H
    rw [← critical_eq,norm_div,← dist_eq_norm,← dist_eq_norm]
  rw [t,w,norm_div,← dist_eq_norm] at p
  have f := dist_pos.mpr e
  rw [← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff_of_pos_right f] at p
  exact p

public lemma ratio_bound (u : 0 < R) (v : 0 < r) (e : 1 ≤ K) (g : r ≤ K*R)
    (s : 0 ≤ D) (z : R ≤ D*r) :
    |Real.log (R/r)| ≤ Real.log K + Real.log (1+D) := by
  have w := Real.log_nonneg e
  have k := Real.log_nonneg (show 1 ≤ 1+D by linarith only [s])
  apply abs_le.mpr
  constructor
  · have i := Real.log_le_log (by positivity : 0 < r/R) ((div_le_iff₀ u).mpr g)
    rw [← inv_div,Real.log_inv] at i
    linarith only [i,k]
  have i := Real.log_le_log (by positivity : 0 < R/r)
    (((div_le_iff₀ v).mpr z).trans (le_add_of_nonneg_left one_pos.le))
  linarith only [i,w]

end Barrier

namespace Barrier

public theorem from_pole (s : InfiniteReturns c) (l : 0 < n) (p : 1 ≤ K)
    (h : (quad c)^[m] y = 0) (a : dist y c ≤ K*dist (critical n c) c) :
    ∃ j ≤ m+n, ∃ x, (quad c)^[j] x = 0 ∧ dist x c ≤ dist y c ∧
      dist x c*‖dyn c n‖ ≤ 1056*dist (critical n c) c *
        (Real.log K + Real.log (1+‖dyn c n‖) + 12) := by
  obtain ⟨x,⟨j,q,f⟩,u,w⟩ := Carve.Clearance.closest (fun i _ ↦ s.no_center i)
    (show Punctures.Preimages.Earlier c (m+n+1) y from ⟨m,by omega,h⟩)
  have Y := w y ⟨m,by omega,h⟩
  rw [dist_comm c] at Y u
  have Z := u.trans_le Y
  have W := (mul_pos_iff_of_pos_left (one_pos.trans_le p)).mp (Z.trans_le a)
  refine ⟨j,by omega,x,f,Y,?_⟩
  by_cases z : dist (critical n c) c ≤ ‖dyn c n‖ * dist y c
  · have e : ∀ i ≤ m+n, ∀ t ∈ ball c (dist x c), (quad c)^[i] t ≠ 0 := by
      intro i b t d g
      have E := w t ⟨i,by omega,g⟩
      rw [dist_comm c] at E
      exact (mem_ball.mp d).not_ge E
    exact (logarithmic l u (dist_pos.mp Z) h e).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left (ratio_bound W Z p a (norm_nonneg _) z) 12)
      (by positivity))
  have E := Real.log_nonneg p
  have F := Real.log_nonneg (show 1 ≤ 1+‖dyn c n‖ from
    le_add_of_nonneg_right (norm_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left Y (norm_nonneg (dyn c n)),not_le.mp z,W,
    mul_nonneg W.le E,mul_nonneg W.le F]

public lemma nearby (s : InfiniteReturns c) (n : ℕ) :
    ∃ m ≤ n, ∃ y, (quad c)^[m] y = 0 ∧
      dist y c ≤ (2*10^121)*dist (critical (n+1) c) c := by
  have W : Carve.Clearance.Outside c (n+1) (1/2) := by
    intro H _ w m z
    apply s.exceptional_mem.2
    change c ∈ attracting
    rw [← components_cover,← z]
    apply mem_iUnion.mpr
    refine ⟨H,?_⟩
    rw [← Dirichlet.image]
    exact ⟨w,mem_ball_zero_iff.mpr (by linarith only [m]),rfl⟩
  obtain ⟨y,⟨m,k,E⟩,D⟩ := Carve.Clearance.earlier W (by norm_num) le_rfl (Nat.lt_succ_self n)
  refine ⟨m,by omega,y,E,?_⟩
  rw [critical_eq,iterate_succ_apply',← critical_eq,quad,dist_eq_norm (critical n c ^ 2 + c),
    add_sub_cancel_right,norm_pow]
  linarith only [D]

end Barrier

/-- Arbitrarily large return slopes force an earlier preimage on a
scale smaller than the return distance. The estimate is logarithmic
in the slope after multiplying by that slope. -/
public theorem Barrier.fast (s : InfiniteReturns c) (n : ℕ) :
    ∃ j ≤ 2*n+1, ∃ x, (quad c)^[j] x = 0 ∧
      dist x c ≤ (2*10^121)*‖critical n c‖^2 ∧
      dist x c*‖dyn c (n+1)‖ ≤ 1056*‖critical n c‖^2 *
        (Real.log (2*10^121) + Real.log (1+‖dyn c (n+1)‖) + 12) := by
  obtain ⟨m,l,y,h,a⟩ := Barrier.nearby s n
  obtain ⟨j,i,x,b,d,t⟩ := Barrier.from_pole s (Nat.succ_pos n) (by norm_num) h a
  have e : dist (critical (n+1) c) c = ‖critical n c‖^2 := by
    rw [critical_eq,iterate_succ_apply',← critical_eq,quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  rw [e] at t a
  exact ⟨j,by omega,x,b,d.trans a,t⟩

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
