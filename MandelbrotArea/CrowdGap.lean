module

public import MandelbrotArea.PhaseAgreement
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
A separation radius for centers of the same period

The disk is free of shorter periods. Higher periods are unrestricted.
A close pair forces a large multiplier derivative at some center of
that same period in the disk.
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
open Complex (exp)
namespace Crowd
open Double
variable {h F : ℂ → ℂ} {d M : ℝ}

namespace Region
variable (s : Region a R n A)
include s

public lemma path (hn : 0 < n) (u : Pull a (2*R) n g) (e : g a = a) :
    Rigidity.Path a (width R A) n g := by
  have j := s.branch u e
  have sub := s.sub.trans s.inner
  refine ⟨s.positive,s.width_le.trans (j.radius hn),e,fun _ h ↦ s.free _ (sub h),
    ⟨u.ana.mono sub,fun _ h ↦ u.ends _ (sub h)⟩,?_⟩
  rintro (_|i) l t x hx
  · omega
  obtain ⟨h,m⟩ := j.mark (show i < n from t)
  have c := LevelLog.interior (m.ana.mono s.inner) s.pos
    ((j.level_iff t m (mem_ball_self (by linarith [s.pos]))).mpr e)
    (rate_large s.size) (fun _ ↦ s.slow u e t m) hx
  have p : 0 < ‖g x - Rigidity.point g (i+1) x‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (marks_apart s.free u l t x (sub hx)))
  rw [← m.trace x (sub hx),norm_mul]
  linarith only [mul_lt_mul_of_pos_left c p]

public theorem separate (hit : critical n a = 0) (b : z ∈ ball a (width R A))
    (v : critical n z = 0) : a = z := by
  rcases n.eq_zero_or_pos with l|l
  · subst n
    exact hit.trans v.symm
  obtain ⟨g,u,e⟩ := moving s.free le_rfl ((critical_eq _ _).symm.trans hit)
    (by linarith [s.pos])
  exact (s.path l u e).unique b (s.agree u e b v)

end Region

public theorem crowded (p : 0 < R) (u : 0 ≤ A) (v : clear a (2*R) n)
    (hit : critical n a = 0) (e : a ≠ z) (b : z ∈ ball a (width R A)) (t : critical n z = 0) :
    ∃ x ∈ closedBall a R, critical n x = 0 ∧ A * rate A < R * ‖centerDerivative x n‖ := by
  by_contra! w
  have s : Region a R n A := ⟨p,u,v,w⟩
  exact e (s.separate hit b t)

public theorem crowded_components (p : 0 < R) (u : 0 ≤ A)
    (v : clear a (2*R) n) (hit : critical n a = 0)
    (e : a ≠ z) (b : z ∈ ball a (width R A)) (t : critical n z = 0) :
    ∃ H : ↑components, period H = n+1 ∧ (central H).val ∈ closedBall a R ∧
      A * rate A < R * jac H := by
  obtain ⟨x,q,f,l⟩ := crowded p u v hit e b t
  obtain ⟨H,rfl,w⟩ := LocalSize.hit f
  have j := period_pos H
  have y := Nat.le_of_dvd (Nat.succ_pos n) w
  have k : period H = n+1 := by
    by_contra g
    exact v _ (closedBall_subset_ball (by linarith : R < 2*R) q) _ (by omega)
      (central_hit H).hit
  exact ⟨H,k,q,by unfold jac; rw [k,Nat.add_sub_cancel]; exact l⟩

end Crowd

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
