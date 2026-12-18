module

public import MandelbrotArea.RamifiedPost
public import MandelbrotArea.DoubleSpacing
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
# Zeros at the doubled period require only a single moving preimage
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

open Complex (exp)
open MandelbrotArea.LevelLog

public theorem exact_double (u : Pull a R q f) (v : x ∈ ball a R)
    (z : second q f x = 0) :
    ∃ H : ↑components, (central H).val = x ∧ period H = 2*(q+1) := by
  have t := second_factor u v
  rw [z,mul_zero,eq_comm,sub_eq_zero] at t
  obtain ⟨y,j⟩ := second_zero u v z
  obtain ⟨H,rfl,d⟩ := LocalSize.hit y
  have w : q+1 < period H := by
    by_contra! k
    have a := period_pos H
    have m := (central_hit H).hit
    rcases (show period H-1 ≤ q by omega).eq_or_lt with e|e
    · exact j (e ▸ m)
    obtain ⟨i,l,r⟩ := repeats m (q+1)
    apply u.simple_root (by omega : period H-1-i < q) v
    change (quad (central H).val)^[period H-1-i] (f (central H).val) = 0
    rw [← t,r,stage,Nat.add_sub_of_le l,m]
  refine ⟨H,rfl,?_⟩
  obtain ⟨i,h⟩ := d
  rcases lt_trichotomy i 1 with l|l|l
  · rw [show i = 0 by omega,mul_zero] at h
    omega
  · rw [l,mul_one] at h
    omega
  have k := Nat.mul_le_mul_left (period H) (show 2 ≤ i by omega)
  omega

public lemma log_deriv (s : AnalyticOnNhd ℂ g (ball a R))
    (h : ∀ z ∈ ball a R, exp (g z) = second q f z)
    (u : x ∈ ball a R) (e : exp (g x) = 1) :
    deriv (second q f) x = deriv g x := by
  have t := (((s x u).differentiableAt.hasDerivAt.cexp).congr_of_eventuallyEq
    (show second q f =ᶠ[𝓝 x] fun v ↦ exp (g v) from
      (isOpen_ball.eventually_mem u).mono (fun _ b ↦ (h _ b).symm))).deriv
  rwa [e,one_mul] at t

public lemma regular_second (s : Pull a R q f)
    (u : x ∈ ball a R) (e : second q f x = 1)
    (v : 0 < ‖deriv (second q f) x‖) : f x = x := by
  have d := (second_hit s u).mp e
  have y : AnalyticAt ℂ (fun t ↦ secant t t (f t) q) x :=
    (ReturnJet.quotients analyticAt_id analyticAt_id (s.ana x u) q).1
  have b := ReturnJet.secant_id x x (f x) q
  rw [(state _ _ _).1,(state _ _ _).1,s.ends _ u,sub_zero,← critical_eq,d] at b
  by_contra j
  have r := (mul_eq_zero.mp b.symm).resolve_right (sub_ne_zero.mpr (Ne.symm j))
  apply norm_pos_iff.mp v
  unfold second
  rw [(((critical_entire q x).hasDerivAt.fun_mul
    y.differentiableAt.hasDerivAt).const_add 1).deriv,r,d,zero_mul,mul_zero,add_zero]

end
end MandelbrotArea.Periods.Ramified
