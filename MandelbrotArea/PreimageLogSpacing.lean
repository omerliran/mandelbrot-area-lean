module

public import MandelbrotArea.PreimageModuli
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
A uniform-in-depth logarithmic loss using just the final dynamical derivative.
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

public lemma log_scale (p : 0 < M) (b : 1/(4*M) ≤ ‖x‖) (t : ‖y‖ ≤ 2)
    (v : 1/(4*M) ≤ ‖y‖) (e : ‖x‖ ≤ 2) :
    |Real.log (‖x‖/‖y‖)| ≤ Real.log (8*M) := by
  have l := (show 0 < 1/(4*M) by positivity).trans_le b
  have u := (show 0 < 1/(4*M) by positivity).trans_le v
  rw [abs_le,Real.log_div l.ne' u.ne']
  rw [div_le_iff₀ (by positivity)] at b v
  constructor
  · have q : Real.log ‖y‖ ≤ Real.log (8*M*‖x‖) :=
      Real.log_le_log u (by linarith only [b,t])
    rw [Real.log_mul (by positivity) l.ne'] at q
    linarith only [q]
  have q : Real.log ‖x‖ ≤ Real.log (8*M*‖y‖) :=
    Real.log_le_log l (by linarith only [v,e])
  rw [Real.log_mul (by positivity) u.ne'] at q
  linarith only [q]

namespace Nearest
variable (s : Nearest a n r)
include s

public lemma gain : 0 ≤ Real.log (8*‖dyn a n‖) := by
  have b := s.first.clear _ s.positive_depth
  rw [div_le_iff₀ (by have p := norm_pos_iff.mpr s.first.regular; positivity)] at b
  have u := (Transverse.Post.of_center s.first.hit s.first.earlier).bounded 0 (Nat.zero_le _)
  exact Real.log_nonneg (by linarith only [b,mul_le_mul_of_nonneg_right u (norm_nonneg (dyn a n))])

public lemma targets : Targets a n (Real.log (8*‖dyn a n‖)) := by
  intro i l
  have k : i < n := by omega
  have b := (Transverse.Post.of_center s.first.hit s.first.earlier).bounded
  refine ⟨critical (i+1) a,s.first.earlier _ l,⟨n-(i+1),by omega,?_⟩,
    log_scale (norm_pos_iff.mpr s.first.regular) (s.first.clear _ k) (b _ l.le)
      (s.first.clear _ l) (b _ k.le)⟩
  rw [stage,Nat.add_sub_of_le k,s.first.hit]

public theorem spacing : Spaced a n (10^11*(Real.log (8*‖dyn a n‖)+12)) :=
  s.spaced s.gain s.targets

end Nearest

public theorem log_spacing (o : 0 < R) (w : clear (central H).val R (period H-1))
    (z : critical (period H-1) b = 0) (e : b ≠ (central H).val) :
    R ≤ cost (10^11*(Real.log (8*‖dyn (central H) (period H-1)‖)+12))*dist b (central H).val := by
  have p : 0 < period H-1 := by
    by_contra! l
    have v := (central_hit H).hit
    rw [Nat.eq_zero_of_le_zero l] at v z
    exact e (z.trans v.symm)
  obtain ⟨r,s⟩ := nearest_exists (central_hit H) p (before H (Dirichlet.center_in H))
  exact compare o w z e (by linarith only [s.gain]) s.spacing

end Preimages

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
