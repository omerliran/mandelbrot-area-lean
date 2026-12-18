module

public import MandelbrotArea.MotionDistance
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
# A step that works in either direction

An additive tolerance at the selected scale handles pairs initially
closer than the threshold, by using the reverse estimate as needed.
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

public structure Hop (S : Set (ℂ → ℂ)) (b x : ℂ) (m : ℕ) (R : ℝ) : Prop where
  pos : 0 < R
  tiny : dist x b ≤ R*step m
  src : Frame S b R
  dst : Frame S x R

namespace Hop
variable (h : Hop S b x m R)
include h

public lemma symm : Hop S x b m R :=
  ⟨h.pos,(dist_comm _ _).le.trans h.tiny,h.dst,h.src⟩

public lemma shift (y : Y ∈ S) (u : ‖Y b‖ ≤ 4*scale m) :
    1000*dist (Y x) (Y b) ≤ scale m := by
  rw [dist_eq_norm]
  exact h.src.shift h.pos h.tiny y u

public lemma nearby (y : Y ∈ S) (u : ‖Y b‖ ≤ 4*scale m) :
    ‖Y x‖ ≤ 5*scale m := by
  have k := h.shift y u
  rw [dist_eq_norm] at k
  linarith only [k,u,norm_sub_norm_le (Y x) (Y b),scale_pos m]

public lemma pair (y : Y ∈ S) (z : Z ∈ S)
    (u : ‖Y b‖ ≤ 4*scale m ∨ ‖Y x‖ ≤ 4*scale m)
    (v : ‖Z b‖ ≤ 4*scale m ∨ ‖Z x‖ ≤ 4*scale m) :
    100*dist (Y x - Y b) (Z x - Z b) ≤ dist (Y b) (Z b) + 1/scale m := by
  have both (W : ℂ → ℂ) (w : W ∈ S)
      (t : ‖W b‖ ≤ 4*scale m ∨ ‖W x‖ ≤ 4*scale m) :
      ‖W b‖ ≤ 5*scale m ∧ ‖W x‖ ≤ 5*scale m := by
    have := scale_pos m
    exact t.elim (fun f ↦ ⟨by linarith,h.nearby w f⟩)
      (fun f ↦ ⟨h.symm.nearby w f,by linarith⟩)
  obtain ⟨y₁,y₂⟩ := both Y y u
  obtain ⟨z₁,z₂⟩ := both Z z v
  have a := scale_pos m
  have d := norm_nonneg ((Y x-Z x)-(Y b-Z b))
  have l : 0 < 1/scale m := by positivity
  rw [dist_eq_norm,dist_eq_norm,show (Y x-Y b)-(Z x-Z b)=(Y x-Z x)-(Y b-Z b) by ring]
  by_cases k : 1 ≤ 1000*scale m*‖Y b-Z b‖
  · linarith only [d,l,h.src.separated h.pos h.tiny y z y₁ z₁ k]
  by_cases t : 1 ≤ 1000*scale m*‖Y x-Z x‖
  · have i := h.dst.separated h.pos h.symm.tiny y z y₂ z₂ t
    rw [norm_sub_rev (Y b-Z b)] at i
    linarith only [i,l,d,norm_sub_norm_le (Y x-Z x) (Y b-Z b)]
  apply le_of_mul_le_mul_left _ a
  rw [mul_add,mul_one_div_cancel a.ne']
  linarith only [k,t,mul_le_mul_of_nonneg_left (norm_sub_le (Y x-Z x) (Y b-Z b)) a.le,
    mul_nonneg a.le (norm_nonneg (Y b-Z b))]

end Hop

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
