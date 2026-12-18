module

public import MandelbrotArea.PeerGap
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
Exclusion of other centers of the same period in a prescribed multiplier disk from clearance at shorter periods alone.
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

public lemma closest (e : b ≠ a) (z : critical n b = 0) :
    ∃ y, 0 < dist y a ∧ dist y a ≤ dist b a ∧ critical n y = 0 ∧
      ∀ x ∈ ball a (dist y a), critical n x = 0 → x = a := by
  classical
  let Z := ((gleason n).aroots ℂ).toFinset.erase a
  have u (x : ℂ) : x ∈ Z ↔ x ≠ a ∧ critical n x = 0 := by
    rw [Finset.mem_erase,Multiset.mem_toFinset,Polynomial.mem_aroots,gleason_eval]
    exact and_congr_right' (and_iff_right (gleason_monic _).1.ne_zero)
  obtain ⟨y,t,f⟩ := Z.exists_min_image (fun y ↦ dist y a) ⟨b,(u b).mpr ⟨e,z⟩⟩
  obtain ⟨w,h⟩ := (u y).mp t
  refine ⟨y,dist_pos.mpr w,f _ ((u b).mpr ⟨e,z⟩),h,?_⟩
  intro x v d
  exact Classical.byContradiction fun j ↦ (mem_ball.mp v).not_ge (f x ((u _).mpr ⟨j,d⟩))

@[expose] public def buffer (A : ℝ) :=
  1 + max (gapCost (Real.exp (max 64 (8*Real.log A)))) (200000000*Real.exp 120*A)

public lemma buffer_large (u : 0 < A) : A < buffer A := by
  have p := Real.one_le_exp_iff.mpr (show 0 ≤ (120:ℝ) by norm_num)
  unfold buffer
  linarith only [mul_le_mul_of_nonneg_right p u.le,u,
    le_max_right (gapCost (Real.exp (max 64 (8*Real.log A)))) (200000000*Real.exp 120*A)]

public theorem separate (u : 0 < A) (k : FirstHit a n) (v : NoShort a n)
    (p : 0 < R) (w : clear a R n) (t : buffer A ≤ R*‖centerDerivative a n‖)
    (m : dist b a * ‖centerDerivative a n‖ ≤ A) (z : critical n b = 0) : b = a := by
  rcases n.eq_zero_or_pos with r|r
  · subst n
    exact z.trans k.hit.symm
  obtain ⟨j,y,f⟩ := (Finset.range n).exists_min_image (fun i ↦ ‖critical i a‖)
    ⟨0,Finset.mem_range.mpr r⟩
  have i := Finset.mem_range.mp y
  let L := Real.log (‖critical j a‖ * ‖dyn a n‖)
  have y₁ := norm_pos_iff.mpr (k.earlier j i)
  have y₂ := norm_pos_iff.mpr k.regular
  have y₃ := norm_pos_iff.mpr (centerDerivative_ne k.hit k.earlier)
  have l : max 64 (8*Real.log A) ≤ L := by
    unfold L
    rw [Real.le_log_iff_exp_le (mul_pos y₁ y₂)]
    by_contra! d
    have q := (k.all_gaps v p w i).trans (gapCost_mono (by positivity) d.le)
    exact (show R*‖centerDerivative a n‖ < buffer A from
      lt_of_le_of_lt (q.trans (le_max_left _ _)) (lt_one_add _)).not_ge t
  have e : A ≤ Real.exp (L/8) :=
    (Real.log_le_iff_le_exp u).mp (by linarith only [(max_le_iff.mp l).2])
  obtain ⟨g,h,b₀⟩ := moving w le_rfl ((critical_eq n a).symm.trans k.hit) p
  have s : Motion a R n j g L := ⟨p,w,h,b₀,v,i,fun _ j ↦ f _ (Finset.mem_range.mpr j),
    (Real.exp_log (mul_pos y₁ y₂)).symm,(max_le_iff.mp l).1⟩
  by_contra neq
  obtain ⟨x,o,d,q,j⟩ := closest neq z
  have c := (mul_le_mul_of_nonneg_right d y₃.le).trans m
  have r : outer (dist x a) ≤ safe R := by
    have y := le_max_right (gapCost (Real.exp (max 64 (8*Real.log A)))) (200000000*Real.exp 120*A)
    apply le_of_mul_le_mul_right _ y₃
    unfold outer safe
    unfold buffer at t
    linarith only [y,t,mul_le_mul_of_nonneg_left c (Real.exp_pos 120).le]
  exact (dist_pos.mp o) (s.gap o r j (c.trans e) (mem_ball.mpr (by linarith only [o])) q).symm

public theorem same_period (u : 0 < A) (p : 0 < R)
    (w : clear (central H).val R (period H-1)) (t : buffer A ≤ R*jac H)
    (m : dist b (central H).val * jac H ≤ A) (z : critical (period H-1) b = 0) :
    b = (central H).val :=
  separate u (central_hit H) (before H (Dirichlet.center_in H)) p w t m z

end Peers

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
