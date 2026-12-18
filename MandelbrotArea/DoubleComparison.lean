module

public import MandelbrotArea.DoubleMark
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
Separation between the two logarithmic derivatives

Use the return gap bound at each contact of a moving critical value.
If a derivative is large the corresponding return times the last
dynamical derivative is large as well.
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

open LevelLog Schottky
open Complex (exp)
namespace Double
variable {h F : ℂ → ℂ} {d M : ℝ}

@[expose] public def cutoff : ℝ := 65536 * max 163840 (32 * gapCost 1024)

public lemma threshold : 163840 ≤ cutoff := by
  unfold cutoff
  linarith only [le_max_left (163840 : ℝ) (32 * gapCost 1024)]

public lemma no_short (v : FirstHit x n) : NoShort x n := by
  obtain ⟨U,rfl,h⟩ := LocalSize.hit v.hit
  have a := period_pos U
  have d := Nat.le_of_dvd (Nat.succ_pos n) h
  have k : period U - 1 = n := by
    by_contra l
    exact v.earlier _ (show period U - 1 < n by omega) (central_hit U).hit
  rw [← k]
  exact before U (Dirichlet.center_in U)

private lemma compare {T X Y : ℝ} (t : 1 ≤ 4*T) (o : 0 ≤ X) (p : 0 ≤ Y)
    (e : T^2*X = Y) (m : cutoff ≤ M) (u : Y ≤ M) (g : 2*Y ≤ gapCost T) :
    4*X ≤ M/65536 := by
  have r : 0 ≤ T := by linarith
  rcases le_total T 1024 with l|l
  · have q := gapCost_mono r l
    have b := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) (by linarith : 1/4 ≤ T) 2) o
    unfold cutoff at m
    linarith only [b,e,m,g,q,le_max_right (163840:ℝ) (32 * gapCost 1024)]
  · have b := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1024) l 2) o
    linarith only [p,u,b,e]

namespace Test
variable (s : Test a R n g f) (mx : LevelLog.Peak f a R z d M) (big : cutoff ≤ M)
include s mx big

public theorem slower (l : i < n) (k : Mark a R g h i)
    (w : ℂ) (v : w ∈ closedBall a R) (e : exp (h w) = 1) :
    4*((R-dist w a)*‖deriv h w‖) ≤ M/65536 := by
  have b := s.inner v
  have t := (s.level_iff l k b).mp e
  have j : FirstHit w n := ⟨s.at_center t b,s.free _ b⟩
  have m := sub_nonneg.mpr (mem_closedBall.mp v)
  have q : clear w R n := by
    have a' : ball w R ⊆ ball a (2*R) := ball_subset_ball' (by linarith [mem_closedBall.mp v])
    exact fun _ hw ↦ s.free _ (a' hw)
  apply compare (T := ‖critical i w‖ * ‖dyn w n‖) (Y := (R-dist w a) * ‖deriv f w‖)
    _ (mul_nonneg m (norm_nonneg _)) (mul_nonneg m (norm_nonneg _)) _ big
    (mx.top _ ⟨v,real_zero (s.contact t b)⟩)
  · have g := j.all_gaps (no_short j) s.pos q l
    rw [s.jacobian b t] at g
    linarith only [g,mul_nonneg (dist_nonneg (x := w) (y := a)) (norm_nonneg (deriv f w))]
  · have r := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<4)
      (norm_pos_iff.mpr j.regular))).mp (j.clear _ l)
    linarith only [r]
  · rw [s.cross v t,← s.mark_slope l k b e]
    ring

public theorem controlled (l : i < n) (k : Mark a R g h i)
    (w : ℂ) (v : w ∈ LevelLog.level h a R) :
    (R-dist w a)*‖deriv h w‖ ≤ M/65536 := by
  have q := (s.level_iff l k (mem_ball_self (by linarith [s.pos]))).mpr s.base
  refine LevelLog.extend (k.ana.mono s.inner) s.pos (real_zero q) ?_ (s.slower mx big l k) w v
  unfold cutoff at big
  linarith only [big,le_max_left (163840 : ℝ) (32 * gapCost 1024)]

end Test

end Double

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
