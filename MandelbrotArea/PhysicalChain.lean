module

public import MandelbrotArea.ChainDerivative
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
# Returning to dynamical coordinates

An affine change of coordinates carries the puncture avoiding
chain to a sequence of physical disks which exclude all competing
preimages of zero.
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

public structure Labels (S : Set (ℂ → ℂ)) (c x v : ℂ) (n q : ℕ) : Prop where
  nonzero : v ≠ 0
  one : ∃ i ≤ n, (quad c)^[i] (x+v) = 0
  capture : ∃ I : Finset ℂ, I.card ≤ q ∧ ∀ i ≤ n, ∀ z, (quad c)^[i] z = 0 →
    (i = n ∧ z ∈ I) ∨ ∃ Y ∈ S, Y ≠ 0 ∧ z = x+v*Y c

namespace Labels
variable (h : Labels S c x v n q)
include h

public lemma guard (k : Clear S c m w) :
    Guard c n (‖v‖ * unit m) q (x + v*w) := by
  obtain ⟨I,t,l⟩ := h.capture
  have u (i) (p : i ≤ n) (z) (b : z ∈ ball (x+v*w) (‖v‖ * unit m))
      (d : (quad c)^[i] z = 0) : i = n ∧ z ∈ I := by
    rcases l _ p _ d with r|⟨Y,y,r,a⟩
    · exact r
    rw [a,mem_ball,dist_add_left,dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm,dist_comm] at b
    exact False.elim (b.not_ge (mul_le_mul_of_nonneg_left (k.away _ y r) (norm_nonneg _)))
  exact ⟨fun _ p _ b e ↦ p.ne (u _ p.le _ b e).1,I,t,fun _ b d ↦ (u _ le_rfl _ b d).2⟩

public lemma convert (d : Route S c m l w) (e : x + v*w = c) :
    Walk (Guard c n (‖v‖ * unit m) q) (‖v‖ * unit m/16) x c l := by
  have f := Walk.replace (m:=1) (R:=‖v‖ * unit m/16)
    (fun y ↦ x+v*y) d (fun _ k ↦ h.guard k) (by
      intro y z y₀ z₀ u
      exact Walk.cons (h.guard y₀) (by
        rw [dist_add_left,dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm]
        linarith only [mul_le_mul_of_nonneg_left u (norm_nonneg v)]) (Walk.nil _ (h.guard z₀)))
  simpa only [mul_zero,add_zero,one_mul,e] using f

end Labels

public lemma Landing.neighbor (h : Landing c x n) (k : (quad c)^[i] (x+v) = 0)
    (l : i ≤ n) (d : v ≠ 0) (b : 0 < B) (s : clearance c n B) :
    B ≤ 4 * ‖mulAt c x n‖ * ‖v‖ := by
  obtain ⟨g,u,e⟩ := Visits.land b h.zero (fun _ q ↦ by rw [dist_zero_right]; exact s _ q)
  have w := u.slope Charts.center_mem
  rw [e] at w
  by_contra! a
  have j := norm_pos_iff.mpr h.reg
  have t : x+v ∈ ball (g 0) (‖deriv g 0‖/4) := by
    rw [e,mem_ball,dist_eq_norm,add_sub_cancel_left,lt_div_iff₀ (by norm_num)]
    apply lt_of_mul_lt_mul_left _ j.le
    linarith only [a,w]
  obtain ⟨z,p,y⟩ := koebe_quarter u.ana u.inj t
  rw [← y] at k
  rcases l.eq_or_lt with q|q
  · subst i
    have r := u.solves _ p
    rw [k,zero_add] at r
    have z₀ := (mul_eq_zero.mp r.symm).resolve_left (Complex.ofReal_ne_zero.mpr b.ne')
    rw [z₀,e] at y
    exact d (add_left_cancel (y.symm.trans (add_zero x).symm))
  have r := u.slope p
  rw [mulAt,precritical_zero q k,norm_zero,zero_mul] at r
  exact b.ne r

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
