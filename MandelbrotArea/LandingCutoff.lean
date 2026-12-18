module

public import MandelbrotArea.LandingConsistent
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
# A real obstruction on a proper tail cannot precede a nested return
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

open Renorm.RealBounds
open MandelbrotArea.Rigidity.Segment.Records
open scoped ComplexConjugate
variable {s t d₀ : ℝ}

public lemma tail_shadow (u : Row t p) (w : Row t q) (h : Shadow t q (quad t z))
    (l : p ≤ q) :
    Shadow t p (quad t ((quad (t:ℂ))^[q-p] z)) := by
  have v := u.pos
  rw [← iterate_succ_apply' (quad (t:ℂ)) (q-p) z,show (q-p).succ=q-(p-1) by omega,
    same_tail u w h l (by omega)]
  exact Segment.mark_shadow u (left_mem_Icc.mpr u.record.leg.lt.le)

public lemma shadow_ends (w : Row t q) (h : Shadow t q (quad t z)) :
    (quad (t:ℂ))^[q] z = 0 := by
  rw [← Nat.sub_add_cancel w.pos,iterate_succ_apply,h.ends]

public lemma tail_inherit (w : Row t q) (h : Shadow t q (quad t z))
    (k : Stops t ((quad (t:ℂ))^[j] z) (q-j) H) (l : j ≤ m)
    (v : m + period H ≤ q) : Stops t ((quad (t:ℂ))^[m] z) (q-m) H := by
  have r := k.inherit w.infinite.infinite (remains (shadow_ends w h) (by omega))
    (j:=m-j) (by omega)
  rwa [← iterate_add_apply,Nat.sub_add_cancel l,show q-j-(m-j) = q-m by omega] at r

public theorem prior (u : Row t p) (w : Row t q) (h : Shadow t q (quad t z))
    (k : Stops t ((quad (t:ℂ))^[j] z) (q-j) H)
    (r : (central H).val.im = 0) (l : j+p ≤ q) (b : period H ≤ p) :
    (central H).val = ↑u.record.root ∧ period H = p ∧
      Ramified.radius t z q j = u.record.root-t := by
  have a := tail_inherit w h k (m:=q-p) (by omega) (by omega)
  rw [Nat.sub_sub_self (by omega : p ≤ q)] at a
  obtain ⟨f,v,d⟩ := real_first u (tail_shadow u w h (by omega)) a r
  exact ⟨f,v,k.dist_eq.symm.trans (a.dist_eq.trans d)⟩

public theorem lower_period (u : Row t p) (w : Row t q) (h : Shadow t q (quad t z))
    (k : Stops t ((quad (t:ℂ))^[j] z) (q-j) H)
    (r : (central H).val.im = 0) (l : j+p ≤ q) : p ≤ period H := by
  rcases le_total p (period H) with a|a
  · exact a
  exact (prior u w h k r l a).2.1.ge

public lemma stop_mark (w : Row t q) (h : Shadow t q (quad t z))
    (k : Stops t ((quad (t:ℂ))^[j] z) (q-j) H) :
    ∃ R i, j+i < q ∧ period H = i+1 ∧ Segment.Touch q i t R (central H).val := by
  obtain ⟨R,l,i,f,y,g,v,m,d,a,e⟩ := k.data
  refine ⟨R,i,by omega,m,mem_ball.mpr (by rw [dist_comm,k.dist_eq];exact y),f,d,?_,e⟩
  rw [a,← iterate_add_apply]
  exact shadow_at w h (by omega) (by omega)

public theorem nested_period (u : Row t p) (w : Row t q) (h : Shadow t q (quad t z))
    (k : Stops t ((quad (t:ℂ))^[j] z) (q-j) H)
    (r : (central H).val.im = 0) (l : j+p ≤ q) : p ∣ period H := by
  have a := lower_period u w h k r l
  obtain ⟨R,i,v,e,b⟩ := stop_mark w h k
  have y : (central H).val = ↑(central H).val.re := Complex.ext rfl (by simp [r])
  rw [y] at b
  rw [e]
  exact contact_dvd u w (by omega) (by omega) b

public theorem constant_block (u : Row t p) (w : Row t q) (h : Shadow t q (quad t z))
    (k : Stops t ((quad (t:ℂ))^[j] z) (q-j) H)
    (r : (central H).val.im = 0) (l : j+p ≤ q) (d : j ≤ m) (b : m ≤ q)
    (y : ∀ n, j ≤ n → n < m → ¬ p ∣ n) :
    Ramified.radius t z q j = Ramified.radius t z q m := by
  have a := nested_period u w h k r l
  have g := Nat.dvd_sub (rows_dvd u w (by omega)) a
  have t₀ := k.le
  have e : m ≤ q-period H := le_of_not_gt (fun e ↦ y _ (by omega) e g)
  exact k.dist_eq.symm.trans (tail_inherit w h k d (by omega)).dist_eq

public theorem initial_block (u : Row t p) (w : Row t q) (h : Shadow t q (quad t z))
    (k : Stops t ((quad (t:ℂ))^[j] z) (q-j) H)
    (r : (central H).val.im = 0) (l : j+p ≤ q) (d : 0 < j) (b : j ≤ p) :
    Ramified.radius t z q j = Ramified.radius t z q p := by
  apply constant_block u w h k r l b (by omega)
  intro n v y m
  exact y.not_ge (Nat.le_of_dvd (d.trans_le v) m)

public theorem doubling (u : Row t p) (w : Row t q) (h : Shadow t q (quad t z))
    (k : Stops t ((quad (t:ℂ))^[j] z) (q-j) H)
    (r : (central H).val.im = 0) (l : q = 2*p) (d : 0 < j) (b : j ≤ p) :
    (central H).val = ↑u.record.root ∧ period H = p ∧
      Ramified.radius t z q j = u.record.root-t := by
  have m := nested_period u w h k r (by omega)
  apply prior u w h k r (by omega)
  have a := k.le
  by_contra! v
  have y := Nat.le_of_dvd (Nat.sub_pos_of_lt v) (Nat.dvd_sub m (dvd_refl p))
  omega

end Landing

end
end MandelbrotArea.Periods.Ramified
