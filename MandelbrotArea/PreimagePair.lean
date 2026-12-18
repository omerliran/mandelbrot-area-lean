module

public import MandelbrotArea.PreimageLog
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
An earlier pair at comparable distances gives a uniform displacement estimate.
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

public lemma factor (o : 0 < R) (s : Peers.Avoids (Graphs.relative f Y Z) a R)
    (b : ∀ z ∈ ball a R, Z z ≠ Y z)
    (p : 1 ≤ B) (k : dist (f a) (Y a) ≤ B * dist (Z a) (Y a))
    (t : x ∈ ball a (safe R)) : dist (f x) (Y x) ≤ 3*B^2*dist (Z x) (Y x) := by
  have q (z) (m : z ∈ ball a R) := norm_pos_iff.mpr (sub_ne_zero.mpr (b _ m))
  have w := omitted_bound s.ana o s.zero s.one p (by
    rw [Graphs.relative,norm_div,div_le_iff₀ (q _ (mem_ball_self o)),← dist_eq_norm,← dist_eq_norm]
    exact k) t
  rwa [Graphs.relative,norm_div,div_le_iff₀ (q _ (safe_sub o t)),← dist_eq_norm,← dist_eq_norm] at w

public lemma pair (s : Anchor a R n g) (w : i < n) (u : j < n)
    (v : Pull a R i Y) (q : Pull a R j Z) (p : 0 < r)
    (h : r ≤ dist (Y a) a) (k : dist (Y a) a ≤ 10^10*r)
    (l : dist (Z a) a ≤ 10^10*r) (e : r < 1024*dist (Y a) (Z a))
    (t : x ∈ ball a (safe R)) :
    dist x (g x) ≤ 10^54 * dist (Y x) (g x) := by
  have z : ∀ y ∈ ball a R, Z y ≠ Y y :=
    q.distinct v s.free u.le w.le s.pos (by
      intro d; rw [d,dist_self] at e; linarith only [p,e])
  have b (y) (m : y ∈ ball a R) := (distinct s w v m).symm
  have y₁ := Peers.avoids (f:=id) analyticOnNhd_id v.ana q.ana z
    (fun _ m ↦ (v.ne s.free w _ m).symm) (fun _ m ↦ (q.ne s.free u _ m).symm)
  have y₂ := Peers.avoids q.ana v.ana s.pull.ana b z (fun _ m ↦ distinct s u q m)
  have m := factor s.pos y₁ z (by norm_num : (1:ℝ) ≤ 10^14) (by
    rw [id_eq,dist_comm a,dist_comm (Z a)]
    linarith only [k,e,p]) t
  have d := factor s.pos y₂ b (by norm_num : (1:ℝ) ≤ 10^11) (by
    rw [s.base,dist_comm a]
    linarith only [l,k,h,p,dist_triangle_right (Z a) (Y a) a]) t
  rw [id_eq] at m
  rw [dist_comm (g x)] at d
  linarith only [m,d,dist_triangle x (Y x) (g x),dist_nonneg (x:=Y x) (y:=g x)]

public lemma spread (s : Anchor a R n g) (w : i < n) (u : j < n)
    (v : Pull a R i Y) (q : Pull a R j Z)
    (k : dist (Y a) a ≤ 10^10*dist (Z a) a) (t : x ∈ ball a (safe R)) :
    dist (Y x) (g x) ≤ 3*(10^10)^2 * dist (Z x) (g x) := by
  by_cases e : Y a = Z a
  · have y := mem_ball_self (x:=a) s.pos
    have b := safe_sub s.pos t
    rcases lt_trichotomy i j with l|l|l
    · exact (depth_lt s.free y l u.le (v.ends _ y) (by rw [e]; exact q.ends _ y)).elim
    · subst j
      rw [v.unique q s.free w.le y e b]
      exact le_mul_of_one_le_left dist_nonneg (by norm_num)
    exact (depth_lt s.free y l w.le (q.ends _ y) (by rw [← e]; exact v.ends _ y)).elim
  have h (z) (t : z ∈ ball a R) := distinct s u q t
  exact factor s.pos (Peers.avoids v.ana s.pull.ana q.ana h (fun _ b ↦ distinct s w v b)
    (v.distinct q s.free w.le u.le s.pos e)) h (by norm_num) (by rw [s.base]; exact k) t

end Preimages

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
