module

public import MandelbrotArea.PhaseLogarithm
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
Two nearby centers must use the same preimage branch

Equality of the last marks gives equality at the preceding mark up
to a sign. The logarithmic estimate rules out the negative choice.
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

public theorem agree (u : Pull a (2*R) n g) (e : g a = a)
    (t : z ∈ ball a (width R A)) (w : critical n z = 0) : g z = z := by
  suffices ∀ j ≤ n, Rigidity.point g (n-j) z = critical (n-j) z by
    simpa only [Nat.sub_self,Rigidity.point,iterate_zero_apply,critical,id_eq] using this n le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.sub_zero,w]
    exact u.ends _ (s.inner (s.sub t))
  | succ j ih =>
    intro v
    let i := n-(j+1)
    have l : i < n := by unfold i; omega
    have h := ih (by omega)
    rw [show n-j = i+1 by unfold i; omega,Rigidity.point_succ,critical,add_left_inj] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with y|y
    · exact y
    have b := s.relative l (Rigidity.marks u l.le) (meet e i) t
    have ne := s.free z (s.inner (s.sub t)) i l
    rw [y,div_neg,div_self ne,show -(1:ℂ)-1 = -2 by norm_num,norm_neg,Complex.norm_two] at b
    norm_num at b

public lemma branch (u : Pull a (2*R) n g) (e : g a = a) :
    Setting a R n g := ⟨s.pos,s.free,u,e⟩

public lemma slow (u : Pull a (2*R) n g) (e : g a = a) (l : i < n)
    (m : Mark a R g h i) (v : x ∈ closedBall a R) (b : exp (h x) = 1) :
    R * ‖deriv h x‖ ≤ 2 * rate A := by
  have k := s.branch u e
  have y := (k.level_iff l m (s.inner v)).mp b
  have q := k.at_center y (s.inner v)
  have s₀ := s.first v q
  have d : ball x R ⊆ ball a (2*R) := ball_subset_ball' (by linarith [mem_closedBall.mp v])
  have g' : Pull x R n g := ⟨u.ana.mono d,fun _ t ↦ u.ends _ (d t)⟩
  have f := g'.crossing_at (k:=0) s.pos y (by simpa using s₀.earlier)
  simp only [Nat.zero_add,critical,deriv_id,show dyn x 0 = 1 from rfl,one_mul] at f
  have w := s.param v q l
  rw [f,norm_mul,← k.mark_slope l m (s.inner v) b] at w
  have P := norm_pos_iff.mpr (s₀.earlier i l)
  have z := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<4)
    (norm_pos_iff.mpr s₀.regular))).mp (s₀.clear _ l)
  apply le_of_mul_le_mul_left _ P
  linarith only [w,mul_le_mul_of_nonneg_right z
    (mul_nonneg (mul_nonneg P.le s.pos.le) (norm_nonneg (deriv h x)))]

end Region

end Crowd

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
