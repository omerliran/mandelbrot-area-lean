module

public import MandelbrotArea.RescaleShieldTransport
public import MandelbrotArea.PhaseInjection
public import MandelbrotArea.RimReturnGapMatched
public import MandelbrotArea.RamifiedTravel
public import MandelbrotArea.RimPrefixes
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
# A moving preimage controlling intermediate orbit values
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

/-- Comparison with an inverse orbit up to, but excluding, the last image. -/
@[expose] public def Tracks (a x : ℂ) (i : ℕ) (B : ℝ) : Prop :=
  ∀ l < i, ‖critical l a‖ ≤ B * ‖(quad a)^[l] x‖ ∧
    ‖(quad a)^[l] x‖ ≤ B * ‖critical l a‖

public lemma finish (e : (quad a)^[i] x = 0)
    (d : (quad a)^[i] y ≠ 0) (u : l ≤ i) : (quad a)^[l] y ≠ (quad a)^[l] x := by
  intro h
  apply d
  conv_lhs => rw [← Nat.sub_add_cancel u,iterate_add_apply,h,← iterate_add_apply,Nat.sub_add_cancel u]
  exact e

public lemma Tracks.move (p : Tracks c (Z c) i B) (b : 1 ≤ B)
    (u : clear c R (n+1)) (h : Core c R r D H) (v : a ∈ closedBall c r)
    (l : i ≤ n) (g : Pull c R i Z) : Tracks a (Z a) i (Punctures.cost H B) := by
  have o := mem_closedBall_self (x:=c) (dist_nonneg.trans (mem_closedBall.mp v))
  intro j k
  have t (x) (w : x ∈ ball c R) :
      critical j x ≠ (quad x)^[j] (Z x) := by
    rw [critical_eq]
    apply finish (g.ends x w) _ k.le
    rw [← critical_eq]
    exact u x w i (Nat.lt_succ_of_le l)
  have J := carry (f:=critical j) (g:=fun x ↦ (quad x)^[j] (Z x)) h o v b
    (fun x _ ↦ (critical_entire j).analyticAt x)
    (analytic_iterates analyticOnNhd_id g.ana j)
    (fun x w ↦ u x w j (by omega)) (fun _ w ↦ g.simple_root k w) t
  exact ⟨J.upper (p j k).1,J.lower (p j k).2⟩

public lemma Nearest.absent (basis : Nearest c R n Y)
    (h : Core c R r D H) (v : a ∈ closedBall c r)
    (q : j ≤ n) (t : z ∈ ball a (dist (Y a) a / Punctures.cost H 1)) :
    (quad a)^[j] z ≠ 0 := by
  intro e
  have o := mem_closedBall_self (x:=c) (dist_nonneg.trans (mem_closedBall.mp v))
  obtain ⟨Z,p,rfl⟩ := Punctures.extend basis.free (h.inside v) (q.trans (Nat.le_succ n)) e
  obtain ⟨i,l,g⟩ := basis.root
  apply (lt_div_iff₀' (one_pos.trans_le (cost_one le_rfl H))).mp (mem_ball.mp t) |>.not_ge
  apply compare_roots basis.free h l q g p o v le_rfl
  rw [one_mul]
  exact basis.least _ ⟨j,q,p.ends c (h.inside o)⟩

public lemma Tracks.near (p : Tracks a x i B) (b : 1 ≤ B) (e : (quad a)^[i] x = 0)
    (q : 0 < R) (u : ∀ j ≤ i, ∀ y ∈ ball a R, (quad a)^[j] y ≠ 0)
    (l : j < i) (v : z ∈ ball a (R/2)) :
    ‖(quad a)^[j] z‖ ≤ (Punctures.cost 2 B * B) * ‖(quad a)^[j] a‖ := by
  have C : Core a R (R/2) (R/2) 2 := ⟨half_pos q,by linarith,by linarith⟩
  have w := mem_closedBall_self (x:=a) (half_pos q).le
  obtain ⟨t,g⟩ := p j l
  rw [critical_eq] at t g
  have m : (quad a)^[j] x ≠ 0 := by
    intro y
    rw [y,norm_zero,mul_zero] at t
    exact (norm_pos_iff.mpr (u _ l.le _ (mem_ball_self q))).not_ge t
  have J := carry (f:=(quad a)^[j]) (g:=fun _ ↦ (quad a)^[j] x) C w
    (ball_subset_closedBall v) b ((iterate_entire a j).mono (subset_univ _))
    analyticOnNhd_const (u j l.le) (fun _ _ ↦ m)
    (fun _ h ↦ finish e (u _ le_rfl _ h) l.le)
  rw [mul_assoc]
  exact (J.upper t).trans
    (mul_le_mul_of_nonneg_left g (zero_le_one.trans (cost_one b 2)))

@[expose] public def penalty (B : ℝ) := 8*(Punctures.cost 2 B * B)

public lemma penalty_one (b : 1 ≤ B) : 1 ≤ penalty B :=
  one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le (cost_one b 2) b)

public theorem Tracks.disk (p : Tracks a x i B) (b : 1 ≤ B) (e : (quad a)^[i] x = 0)
    (q : 0 < R) (u : ∀ j ≤ i, ∀ y ∈ ball a R, (quad a)^[j] y ≠ 0) :
    ClearDisk a i (R / penalty B) := by
  have k := penalty_one b
  have o := one_pos.trans_le k
  have m := one_le_mul_of_one_le_of_one_le (cost_one b 2) b
  have L : ball a (R / penalty B) ⊆ ball a R :=
    ball_subset_ball (div_le_self q.le k)
  refine ⟨div_pos q o,?_,fun j l y v ↦ u j l y (L v)⟩
  have t := inject_of_moduli (half_pos q) m
    (fun _ l ↦ u _ l.le _ (mem_ball_self q))
    (fun _ l _ v ↦ p.near b e q u l v)
  rwa [penalty,show (8:ℝ)*(Punctures.cost 2 B * B) =
    2*(4*(Punctures.cost 2 B * B)) by ring,div_mul_eq_div_div]

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
