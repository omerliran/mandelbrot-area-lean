module

public import MandelbrotArea.RamifiedRadicand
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
# Continuing a prehistory on the branched parameter disk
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

public theorem precede (h : AnalyticOnNhd ℂ f (ball 0 8))
    (w : AnalyticOnNhd ℂ g (ball 0 8))
    (v : ∀ u ∈ ball (0:ℂ) 8, ∀ i < b, critical i (f u) ≠ g u)
    (k : (quad (f 1))^[b] z = g 1) :
    ∃ y, AnalyticOnNhd ℂ y (ball 0 8) ∧ y 1 = z ∧
      ∀ u ∈ ball (0:ℂ) 8, (quad (f u))^[b] (y u) = g u ∧ mulAt (f u) (y u) b ≠ 0 := by
  induction b generalizing z with
  | zero =>
    exact ⟨g,w,k.symm,fun _ _ ↦ ⟨rfl,one_ne_zero⟩⟩
  | succ b ih =>
    rw [iterate_succ_apply] at k
    obtain ⟨x,r,l,e⟩ := ih (fun u a i t ↦ v u a i (by omega)) k
    have d (u) (a : u ∈ ball (0:ℂ) 8) : x u - f u ≠ 0 := by
      intro j
      apply v _ a b (by omega)
      have l := (e u a).1
      rwa [sub_eq_zero.mp j,← critical_eq] at l
    obtain ⟨y,o,j,t⟩ := square_root (r.fun_sub h) d
      (z := z) (by rw [l,quad,add_sub_cancel_right])
    refine ⟨y,o,j,fun u a ↦ ?_⟩
    have m : quad (f u) (y u) = x u := by rw [quad,← t u a,sub_add_cancel]
    have p : y u ≠ 0 := fun l ↦ d u a (by rw [t u a,l]; norm_num)
    have s : mulAt (f u) (y u) 1 ≠ 0 := by
      rw [mulAt_step]
      exact mul_ne_zero (mul_ne_zero two_ne_zero p) one_ne_zero
    rw [iterate_succ_apply,m,NeutralCycle.weight_add,show point (f u) (y u) 1 = x u from m]
    exact ⟨(e u a).1,mul_ne_zero (e u a).2 s⟩

public lemma terminal {t v : ℂ} (p : Pull a R q f) (s : t ∈ ball a R)
    (l : f t = quad t v) (e : v ≠ 0) : mulAt t v (q+1) ≠ 0 := by
  have m : mulAt t (f t) q ≠ 0 := unramified fun _ b ↦ p.simple_root b s
  rw [NeutralCycle.weight_add,show point t v 1 = f t from l.symm,mulAt_step _ _ 0]
  exact mul_ne_zero m (mul_ne_zero (mul_ne_zero two_ne_zero e) one_ne_zero)

public lemma param_ne (m : d ≠ 0) (v : u ≠ 0) : a ≠ param a d u := by
  rw [param,ne_comm]
  exact ne_of_apply_ne (· - a) (by
    rw [add_sub_cancel_left,sub_self]; exact mul_ne_zero m (pow_ne_zero _ v))

end
end MandelbrotArea.Periods.Ramified
