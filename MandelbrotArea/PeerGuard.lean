module

public import MandelbrotArea.PeerSlope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
A single inverse disk protects the preferred branch against all preimages up to the same depth.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Peers
variable {h F : ℂ → ℂ} {d M T : ℝ}

namespace Motion
variable (s : Motion a R n j g L)
include s

public lemma clearance (b : i ≤ n) (z : (quad a)^[i] x = 0) (e : x ≠ a) :
    dist a (mark g j a) ≤ 4*Real.exp L * dist a x := by
  have p := norm_pos_iff.mpr (s.first.earlier _ s.index)
  have f : Isolated a n ‖critical j a‖ :=
    ⟨p,fun k t ↦ by rw [s.first.hit,dist_zero_right]; exact s.least _ t⟩
  obtain ⟨h,u⟩ := f.pull (Nat.zero_le n)
  have q : ‖deriv h 0‖ / 4 ≤ dist x (h 0) := by
    by_contra! w
    obtain ⟨y,m,v⟩ := koebe_quarter u.1.ana u.1.inj (mem_ball.mpr w)
    rcases b.eq_or_lt with l|l
    · subst i
      have k := u.1.solves y m
      rw [Nat.sub_zero,v,z,s.first.hit,zero_add] at k
      have r := (mul_eq_zero.mp k.symm).resolve_left (Complex.ofReal_ne_zero.mpr p.ne')
      rw [r,u.2] at v
      exact e v.symm
    have k := u.1.slope m
    rw [Nat.sub_zero,v,mulAt,Rigidity.precritical_zero l z,norm_zero,zero_mul] at k
    exact p.ne k
  rw [u.origin s.first.regular (Nat.zero_le n),orbitRadius,show dyn a 0 = 1 from rfl,
    norm_one,mul_one,u.2,show critical 0 a = a from rfl,dist_comm,div_le_iff₀ (by norm_num),
    div_le_iff₀ (norm_pos_iff.mpr s.first.regular)] at q
  rw [s.offset,← s.value]
  linarith only [mul_le_mul_of_nonneg_left q p.le]

public lemma transfer (b : i ≤ n) (v : Pull a R i f) (e : f a ≠ a)
    (t : x ∈ ball a (safe R)) :
    dist (g x) (mark g j x) ≤ Real.exp (5/4*L)*dist (g x) (f x) := by
  have y := mem_ball_self (x:=a) s.pos
  have u := s.marked s.index
  by_cases w : mark g j a = f a
  · have m : mark g j x = f x := by
      rcases lt_trichotomy (n-(j+1)) i with d|d|d
      · exact (depth_lt s.free y d b (u.ends a y) (by rw [w]; exact v.ends _ y)).elim
      · rw [← d] at v
        exact u.unique v s.free (Nat.sub_le _ _) y w (safe_sub s.pos t)
      exact (depth_lt s.free y d (Nat.sub_le _ _) (v.ends a y)
        (by rw [← w]; exact u.ends _ y)).elim
    rw [m]
    exact le_mul_of_one_le_left dist_nonneg (Real.one_le_exp_iff.mpr (by linarith only [s.large]))
  have k : ∀ z ∈ ball a R, f z ≠ g z :=
    v.distinct s.pull s.free b le_rfl s.pos (by rwa [s.base])
  have r := avoids u.ana s.pull.ana v.ana k
    (fun _ h ↦ (s.apart s.index _ h).symm)
    (u.distinct v s.free (Nat.sub_le _ _) b s.pos w)
  have q := small_ratio s.large r.ana s.pos r.zero r.one (by
    rw [Graphs.relative,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (k _ y))),
      ← dist_eq_norm,← dist_eq_norm,s.base,dist_comm _ a,dist_comm (f a) a]
    exact s.clearance b (v.ends a y) e) t
  rw [Graphs.relative,norm_div,div_le_iff₀
    (norm_pos_iff.mpr (sub_ne_zero.mpr (k _ (safe_sub s.pos t)))),← dist_eq_norm,← dist_eq_norm,
    dist_comm _ (g x),dist_comm (f x) (g x)] at q
  exact q

end Motion

end Peers

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
