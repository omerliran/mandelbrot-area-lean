module

public import MandelbrotArea.SingleOmission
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
Motion from a single center to an arbitrary point on a compact disk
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

public lemma Single.guard (s : Single b a R n) (h : Basis b R n g Y) (e : g a = a)
    (d : Core b R r D L) (p : a ∈ closedBall b r) (q : x ∈ closedBall b r)
    (v : c ∈ closedBall b r) (u : Z ∈ marks b R n g Y) (j : Z ≠ 0) (k : 1 ≤ ‖Z c‖) :
    1 / budget L ≤ dist (coord g Y id x) (Z x) := by
  have t := ((s.once h e u j).bounds d p q).2
  have z : Z x ≠ 0 := h.frame.distinct u h.zero j _ (d.inside q)
  rw [norm_div,← mul_div_assoc,le_div_iff₀ (norm_pos_iff.mpr z),one_mul] at t
  rw [dist_comm,dist_eq_norm,div_le_iff₀ (one_pos.trans_le (budget_one _)),budget]
  have o := h.frame.floor d u j v k q
  linarith only [o,mul_le_mul_of_nonneg_left t (zero_le_one.trans (cost_one le_rfl L)),
    norm_nonneg (Z x-coord g Y id x)]

public lemma Core.grow (d : Core b R r D L) :
    Core b R (r+D/2) (D/2) (2*L+2) :=
  ⟨half_pos d.pos,by linarith only [d.room],by linarith only [d.scale]⟩

public lemma Core.half (d : Core b R r D L) :
    Core b R r (D/2) (2*L+2) :=
  ⟨half_pos d.pos,by linarith only [d.pos,d.room],by linarith only [d.pos,d.scale]⟩

public theorem Single.endpoint (s : Single b a R n) (h : Basis b R n g Y) (e : g a = a)
    (d : Core b R r D L) (p : a ∈ closedBall b r) (v : c ∈ closedBall b r)
    (k : ∀ Z ∈ marks b R n g Y, Z ≠ 0 → 1 ≤ ‖Z c‖) :
    EndPoint (marks b R n g Y) (coord g Y id) b R r (D/2) (budget (2*L+2)) := by
  have u : closedBall b r ⊆ closedBall b (r+D/2) :=
    closedBall_subset_closedBall (by linarith only [d.pos])
  refine ⟨h.finite s.mem,h.frame,h.chart analyticOnNhd_id,budget_one _,
    fun t w ↦ s.upper h e d.half p w,?_,fun t w Z j l ↦
      s.guard h e d.half p w v j l (k Z j l)⟩
  intro t w z m
  have o : z ∈ closedBall b (r+D/2) := by
    rw [mem_closedBall]
    linarith only [dist_triangle z t b,mem_closedBall.mp w,
      mem_ball.mp (safe_sub (half_pos d.pos) m)]
  exact (s.upper h e d.grow (u p) o).trans (by nlinarith only [budget_one (2*L+2)])

public theorem single_floor (L : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {b a c : ℂ} {R r D : ℝ} {n : ℕ}, Core b R r D L → Single b a R n →
    a ∈ closedBall b r → c ∈ closedBall b r →
    ∀ i < n, 1 ≤ C * ‖critical i c‖ * ‖dyn c n‖ := by
  obtain ⟨m,l,j⟩ := start_exists (budget (2*L+2))
  refine ⟨fee 1 (m+count m (2*L+2)) (length m (count m (2*L+2))),fee_pos _ _ _,?_⟩
  intro b a c R r D n d s p v i u
  obtain ⟨g,r,e⟩ := s.lift
  obtain ⟨Y,h,k⟩ := closest_basis s.free (d.inside v) (Nat.zero_le i |>.trans_lt u) r
  have w := (s.endpoint h e d p v k).route d.half p
    (by rw [coord,id_eq,e,sub_self,zero_div]) v l j
  exact (at_depth s.free (d.inside v) r).floor (h.labels (d.inside v)) w
    (by rw [coord,id_eq,mul_div_cancel₀ _ (h.sub (d.inside v)),add_sub_cancel]) u

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
