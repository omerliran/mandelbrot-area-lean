module

public import MandelbrotArea.RamifiedSurplus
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
# A secondary return excludes another one at a fixed temporal separation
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

variable {η : ℝ} {N : ℕ}

public lemma Fast.small (s : Fast x z w q b K) (v : 0 < q) (p : ‖x‖ ≤ 4)
    (m : 4*L ≤ η*K) (t : 0 < η) : L*‖w‖ < η := by
  have a := s.high 0 v
  change _ ≤ ‖x‖ at a
  linarith only [mul_le_mul_of_nonneg_right m s.nz.le,mul_le_mul_of_nonneg_left a t.le,
    mul_le_mul_of_nonneg_left p t.le,mul_pos t s.nz,t]

public lemma Fast.weaken (s : Fast x z w q b K) (k : L ≤ K) : Fast x z w q b L := by
  refine ⟨s.nz,s.endpt,s.prior,s.fast,fun i j ↦ ?_,s.hit⟩
  exact (mul_le_mul_of_nonneg_right (by linarith only [k]) s.nz.le).trans (s.high i j)

public lemma Initial.early (s : Initial c N η) (d : dist x c < 3*η)
    (m : L*‖w‖ < η) (l : j ≤ q+N)
    (u : ∀ i < q, L*‖w‖ ≤ ‖critical i x‖) (o : ‖critical j x‖ ≤ η) :
    ∀ i < j, L*‖w‖ ≤ ‖critical i x‖ := by
  intro i k
  rcases lt_or_ge i q with v|v
  · exact u _ v
  by_contra! y
  have z := s.quiet d (y.trans m) k (by omega : j ≤ i+N+1) (critical_eq i x).symm
  rw [← critical_eq] at z
  exact o.not_gt z

public lemma Fast.avoids (s : Fast x z w q b K)
    (u : ∀ i < j, 2*‖w‖ ≤ ‖critical i x‖) : critical j x ≠ 0 := by
  intro e
  obtain ⟨i,_,k⟩ := s.hit
  obtain ⟨n,l,r⟩ := repeats e i
  rw [r] at k
  rcases l.eq_or_lt with rfl|d
  · rw [e,dist_zero_left] at k
    exact lt_irrefl _ k
  have y := dist_triangle (critical n x) w 0
  rw [dist_zero_right,dist_zero_right] at y
  linarith only [u n d,k,y]

public lemma Fast.excludes (s : Fast x z w q b K) (k : 1 ≤ K)
    (h : Initial c N η) (d : dist x c < 3*η) (m : 2*‖w‖ < η) (l : j ≤ q+N) :
    critical j x ≠ 0 := by
  intro y
  have e (i) (l : i < q) : 2*‖w‖ ≤ ‖critical i x‖ := by
    linarith only [s.high i l,mul_le_mul_of_nonneg_right k s.nz.le,s.nz]
  exact s.avoids (h.early d m l e (by rw [y,norm_zero]; exact h.pos.le)) y

public lemma Patch.sizes (s : Patch a x q b R K f) (t : y ∈ ball x (dist x a/8)) :
    y ∈ ball a R := by
  exact ball_subset_ball' (by linarith only [s.size,s.dist_pos]) t

public lemma Patch.misses_more (s : Patch a x q b R K f)
    (k : 1 ≤ K) (h : Initial c N η) (d : dist a c < η) (m : R ≤ η) (u : 8 ≤ η*K)
    (p : 0 < q) (v : ‖a‖ ≤ 2) (l : j ≤ q+N) :
    ∀ y ∈ ball x (dist x a/8), critical j y ≠ 0 := by
  intro y t
  obtain ⟨z,w,_,o⟩ := s.fast y t
  have i := mem_ball.mp (s.sizes t)
  have b : ‖y‖ ≤ 4 := by
    have b := dist_triangle y a 0
    rw [dist_zero_right,dist_zero_right] at b
    linarith only [b,i,v,s.anchor.small]
  exact o.excludes k h
    (by linarith only [dist_triangle y a c,i,d,m,h.pos])
    (o.small p b (by linarith only [u]) h.pos) l

end
end MandelbrotArea.Periods.Ramified
