module

public import MandelbrotArea.PeerObstruction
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
The scale of the nearest strictly earlier dynamical preimage of zero at a center.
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

@[expose] public def Earlier (a : ℂ) (n : ℕ) (z : ℂ) := ∃ i < n, (quad a)^[i] z = 0

public structure Nearest (a : ℂ) (n : ℕ) (r : ℝ) : Prop where
  first : FirstHit a n
  short : NoShort a n
  positive : 0 < r
  attains : ∃ z, Earlier a n z ∧ dist z a = r
  minimum : ∀ z, Earlier a n z → r ≤ dist z a

public lemma nearest_exists (b : FirstHit a n) (p : 0 < n) (s : NoShort a n) :
    ∃ r, Nearest a n r := by
  classical
  have f : {z | Earlier a n z}.Finite := by
    apply (zeros_finite a n).subset
    rintro z ⟨i,h,d⟩
    exact ⟨i,h.le,d⟩
  obtain ⟨z,t,k⟩ := f.toFinset.exists_min_image (fun z ↦ dist z a)
    ⟨0,f.mem_toFinset.mpr ⟨0,p,rfl⟩⟩
  have e : Earlier a n z := f.mem_toFinset.mp t
  refine ⟨dist z a,b,s,dist_pos.mpr ?_,⟨z,e,rfl⟩,fun _ v ↦ k _ (f.mem_toFinset.mpr v)⟩
  rintro rfl
  obtain ⟨i,h,q⟩ := e
  exact b.earlier i h ((critical_eq _ _).trans q)

namespace Nearest
variable (s : Nearest a n r)
include s

public lemma prior (w : i < n) : Earlier a n (critical (i+1) a) :=
  ⟨n-(i+1),by omega,by rw [stage,Nat.add_sub_of_le w,s.first.hit]⟩

public lemma lower (w : i < n) : r ≤ ‖critical i a‖^2 := by
  have k := s.minimum _ (s.prior w)
  rwa [dist_comm,return_offset] at k

public lemma floor : 1 ≤ 16*r*‖dyn a n‖^2 := by
  obtain ⟨z,⟨i,l,q⟩,y⟩ := s.attains
  obtain ⟨f,u⟩ := s.first.separated.pull (Nat.zero_le n)
  have e : ‖deriv f 0‖ / 4 ≤ dist z (f 0) := by
    by_contra! d
    obtain ⟨w,m,j⟩ := koebe_quarter u.1.ana u.1.inj (mem_ball.mpr d)
    have h := u.1.slope m
    rw [Nat.sub_zero,j,mulAt,Rigidity.precritical_zero l q,norm_zero,zero_mul] at h
    exact s.first.separated.pos.ne h
  have d := norm_pos_iff.mpr s.first.regular
  rw [u.origin s.first.regular (Nat.zero_le _),u.2,show critical 0 a = a from rfl,y,
    orbitRadius,show dyn a 0 = 1 from rfl,norm_one,mul_one] at e
  field_simp at e
  linarith only [e]

end Nearest

end Preimages

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
