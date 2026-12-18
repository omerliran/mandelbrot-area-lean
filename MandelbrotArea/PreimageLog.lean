module

public import MandelbrotArea.PreimageRatio
import Mathlib.Analysis.Complex.ExponentialBounds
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
A turn around a much closer preimage would give two contacts joined away from all orbit marks.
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
namespace Preimages
variable {h F : ℂ → ℂ} {d M T : ℝ}

@[expose] public def band (R : ℝ) := safe R/1024/10^9

public lemma band_pos (p : 0 < R) : 0 < band R := by unfold band safe; positivity

public lemma band_le (p : 0 < R) : band R ≤ safe R := by
  unfold band
  linarith only [safe_pos p]

public lemma local_sub (p : 0 < R) : closedBall a (safe R/1024) ⊆ ball a R :=
  (closedBall_subset_ball (by linarith only [safe_pos p] : safe R/1024 < safe R)).trans (safe_sub p)

public lemma local_contact (s : Anchor a R n g) (w : i < n) (v : Pull a R i Y)
    (e : ∀ j < n, 100*dist (Y a) a ≤ ‖critical j a‖^2)
    (l : ∀ z ∈ ball a R, z-Y z = Complex.exp (h z) * (g z-Y z)) :
    LevelLog.LocalContact h a (safe R/1024) := by
  intro U o k d u
  have sub := d.trans (local_sub s.pos)
  have t : Sublevel.Route U n g := by
    refine ⟨o,k,s.pull.ana.mono sub,
      fun _ b ↦ s.pull.ends _ (sub b),fun _ b ↦ s.param (sub b),?_⟩
    rintro (_|j) p b z hz
    · omega
    have q : ‖z-Y z‖ ≤ 3 * ‖g z-Y z‖ := by
      rw [l _ (sub hz),norm_mul,Complex.norm_exp]
      have i := Real.exp_lt_exp.mpr (u z hz)
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9,i]) (norm_nonneg _)
    have m := tiny s w v b (e j b) (d hz)
    rw [norm_sub_rev (Y z)] at m
    have r := norm_pos_iff.mpr (sub_ne_zero.mpr (distinct s w v (sub hz)).symm)
    have y := norm_sub_le (z-Y z) (g z-Y z)
    rw [sub_sub_sub_cancel_right] at y
    linarith only [y,q,r,m]
  have f (x) (t : x ∈ U) (b : Complex.exp (h x) = 1) : g x = x := by
    have j := l x (sub t)
    rw [b,one_mul] at j
    exact (sub_left_inj.mp j).symm
  exact fun _ p _ q a b ↦ t.unique p q (f _ p a) (f _ q b)

public theorem narrow (s : Anchor a R n g) (w : i < n) (v : Pull a R i Y)
    (e : ∀ j < n, 100*dist (Y a) a ≤ ‖critical j a‖^2)
    (u : x ∈ ball a (band R)) : 2*‖x-g x‖ < ‖Y x-g x‖ := by
  have r (z) (hz : z ∈ ball a R) := sub_ne_zero.mpr (distinct s w v hz).symm
  have q : AnalyticOnNhd ℂ (Graphs.relative id Y g) (ball a R) :=
    fun z t ↦ (analyticAt_id.sub (v.ana _ t)).div
      ((s.pull.ana _ t).sub (v.ana _ t)) (r z t)
  obtain ⟨h,p,_,b⟩ := q.exists_log fun z t ↦
    div_ne_zero (sub_ne_zero.mpr (v.ne s.free w z t).symm) (r z t)
  have k (z) (m : z ∈ ball a R) : z-Y z = Complex.exp (h z)*(g z-Y z) := by
    rw [← b z m,Graphs.relative,id_eq,div_mul_cancel₀ _ (r z m)]
  have y : Complex.exp (h a) = 1 := by
    rw [← b _ (mem_ball_self s.pos),Graphs.relative,id_eq,div_eq_one_iff_eq (r _ (mem_ball_self s.pos)),
      s.base]
  have m := (LevelLog.local_control (p.mono (local_sub s.pos)) (by
    have l := safe_pos s.pos; positivity) y (local_contact s w v e k)).2 x u
  have t := safe_sub s.pos (ball_subset_ball (band_le s.pos) u)
  have f : x-g x = (Complex.exp (h x)-1)*(g x-Y x) := by
    rw [sub_mul,← k x t,one_mul,sub_sub_sub_cancel_right]
  rw [f,norm_mul,← mul_assoc,norm_sub_rev (Y x)]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (r _ t)) m

end Preimages

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
