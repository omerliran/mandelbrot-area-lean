module

public import MandelbrotArea.PeerGuard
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
Rigidity excludes a second zero at a short distance in the multiplier scale.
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

namespace Motion
variable (s : Motion a R n j g L)
include s

public lemma short_radius : safe R ≤ 1 := by
  have v : ‖a‖ ≤ 2 := (Transverse.Post.of_center s.first.hit s.first.earlier).bounded 0 (Nat.zero_le _)
  have k : R ≤ ‖a‖ := by
    by_contra! m
    exact s.free 0 (by rwa [mem_ball,dist_zero_left]) 0
      ((Nat.zero_le j).trans_lt s.index) rfl
  unfold safe
  linarith only [v,k]

variable (pd : 0 < d) (room : outer d ≤ safe R)
    (unique : ∀ y ∈ ball a d, critical n y = 0 → y = a)
    (close : d * ‖centerDerivative a n‖ ≤ Real.exp (L/8))
include pd room unique close

public lemma nearer (v : i ≤ n) (u : Pull a R i f) (e : f a ≠ a)
    (t : x ∈ ball a (2*d)) : 2 * ‖x-g x‖ < ‖g x-f x‖ := by
  have z := ball_subset_ball ((outer_le pd).trans room) t
  have m := safe_sub s.pos z
  have k := s.shrink pd room unique close t
  rw [shift,Graphs.relative,id_eq,norm_div,div_le_iff₀
    (norm_pos_iff.mpr (sub_ne_zero.mpr (s.apart s.index _ m).symm)),norm_sub_rev (mark g j x)] at k
  have h := s.transfer v u e z
  rw [dist_eq_norm,dist_eq_norm] at h
  have r := k.trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add,show -3/2*L+5/4*L = -(L/4) by ring,
    Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)] at r
  have y : 2 < Real.exp (L/4) := by linarith only [Real.add_one_le_exp (L/4),s.large]
  rcases (norm_nonneg (x-g x)).eq_or_lt with w|w
  · rw [← w,mul_zero]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (s.pull.distinct u s.free le_rfl v s.pos
      (by rw [s.base]; exact e.symm) _ m))
  exact (mul_lt_mul_of_pos_right y w).trans_le r

public lemma fixed (t : x ∈ ball a (2*d)) (z : critical n x = 0) : g x = x := by
  have m := safe_sub s.pos (ball_subset_ball ((outer_le pd).trans room) t)
  rw [critical_eq] at z
  obtain ⟨f,u,e⟩ := Punctures.extend s.free m le_rfl z
  by_cases w : f a = a
  · exact (s.pull.unique u s.free le_rfl (mem_ball_self s.pos) (s.base.trans w.symm) m).trans e
  have b := s.nearer pd room unique close le_rfl u w t
  rw [e,norm_sub_rev (g x)] at b
  linarith only [b,norm_nonneg (x-g x)]

public theorem gap (t : x ∈ ball a (2*d)) (z : critical n x = 0) : a = x := by
  have l := (outer_le pd).trans room
  have m := (ball_subset_ball (x:=a) l).trans (safe_sub s.pos)
  have p : Rigidity.Path a (2*d) n g := by
    refine ⟨by positivity,l.trans s.short_radius,s.base,fun _ y ↦ s.free _ (m y),
      ⟨s.pull.ana.mono m,fun _ y ↦ s.pull.ends _ (m y)⟩,?_⟩
    rintro (_|i) v b w t
    · omega
    exact s.nearer pd room unique close (Nat.sub_le _ _) (s.marked b)
      (other s.free s.pull v b _ (mem_ball_self s.pos)) t
  exact p.unique t (s.fixed pd room unique close t z)

end Motion

end Peers

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
