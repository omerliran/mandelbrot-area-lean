module

public import MandelbrotArea.PreimagePair
public import MandelbrotArea.PullRegular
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
# Schottky estimates for separated and clustered marks on a single branch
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
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Marked
open Carve

@[expose] public def innerRadius (R : ℝ) := R/(10^225)^4

public lemma inner_pos (p : 0 < R) : 0 < innerRadius R := by unfold innerRadius; positivity

public lemma inner_le (p : 0 < R) : innerRadius R ≤ safe R := by
  unfold innerRadius safe
  linarith only [p]

public lemma inner_sub (p : 0 < R) : ball a (innerRadius R) ⊆ ball a R :=
  (ball_subset_ball (inner_le p)).trans (safe_sub p)

public lemma drift (p : 0 < R) (u : AnalyticOnNhd ℂ F (ball a R))
    (d : ∀ z ∈ ball a (safe R), dist (F z) (F a) ≤ (10^205)^4)
    (m : x ∈ ball a (innerRadius R)) : 10^40 * dist (F x) (F a) < 1 := by
  have t := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (u.mono (safe_sub p)).differentiableOn
    (show MapsTo F (ball a (safe R)) (closedBall (F a) ((10^205)^4)) by
      exact fun _ b ↦ mem_closedBall.mpr (d _ b))
    (ball_subset_ball (inner_le p) m)
  rw [div_mul_eq_mul_div,le_div_iff₀ (safe_pos p)] at t
  have b := mem_ball.mp m
  apply lt_of_mul_lt_mul_right _ (safe_pos p).le
  unfold innerRadius at b
  unfold safe at t ⊢
  linarith only [p,b,t]

public lemma tiny (p : 0 < R) (u : Peers.Avoids F a R)
    (b : 10^190 * ‖F a‖ ≤ 1) (m : x ∈ ball a (innerRadius R)) :
    10^160 * ‖F x‖ ≤ 1 := by
  have d (z) (q : z ∈ ball a (safe R)) : dist (F z) (F a) ≤ 4 := by
    have k := omitted_bound u.ana p u.zero u.one le_rfl (by linarith only [b]) q
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [k,b])
  have t := drift (F:=fun z ↦ (10:ℂ)^150 * F z) p
    (fun z w ↦ analyticAt_const.mul (u.ana z w)) (by
      intro y v
      rw [dist_eq_norm,← mul_sub,norm_mul,norm_pow,Complex.norm_ofNat,← dist_eq_norm]
      linarith only [d _ v]) m
  rw [dist_eq_norm,← mul_sub,norm_mul,norm_pow,Complex.norm_ofNat] at t
  linarith only [norm_sub_norm_le (F x) (F a),t,b]

public lemma tiny_relative (p : 0 < R) (u : Peers.Avoids (Graphs.relative f Y Z) a R)
    (b : 10^190 * dist (f a) (Y a) ≤ dist (Z a) (Y a))
    (v : ∀ z ∈ ball a R, Z z ≠ Y z) (m : x ∈ ball a (innerRadius R)) :
    10^160 * dist (f x) (Y x) ≤ dist (Z x) (Y x) := by
  have q (z) (t : z ∈ ball a R) := norm_pos_iff.mpr (sub_ne_zero.mpr (v z t))
  have d := tiny p u (by
    rw [Graphs.relative,norm_div,← mul_div_assoc,div_le_iff₀ (q _ (mem_ball_self p)),one_mul,
      ← dist_eq_norm,← dist_eq_norm]
    exact b) m
  rwa [Graphs.relative,norm_div,← mul_div_assoc,div_le_iff₀ (q _ (inner_sub p m)),one_mul,
    ← dist_eq_norm,← dist_eq_norm] at d

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
