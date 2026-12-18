module

public import MandelbrotArea.OrbitMarks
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
# Two separated marks control the displacement from a contact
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

namespace Based
variable (h : Based a R n g)
include h

public lemma centered (l : i < n) (m : x ∈ ball a (innerRadius R))
    (q : ∀ z ∈ ball a (safe R), dist z (g z) ≤ (10^205)^4*dist (g z) (post g i z)) :
    10^40 * dist x (g x) < dist (g x) (post g i x) := by
  let W := Graphs.relative id g (post g i)
  have e : W a = 0 := by simp only [W,Graphs.relative,h.base,id_eq,sub_self,zero_div]
  have u : AnalyticOnNhd ℂ W (ball a R) := fun z t ↦
    (analyticAt_id.sub (h.pull.ana _ t)).div
      ((h.hol l _ t).sub (h.pull.ana _ t)) (sub_ne_zero.mpr (h.sep l _ t))
  have a' (z) (v : z ∈ ball a R) := norm_pos_iff.mpr (sub_ne_zero.mpr (h.sep l _ v))
  have d := drift h.pos u (by
    intro z t
    rw [e,dist_zero_right,show W z = Graphs.relative id g (post g i) z from rfl,Graphs.relative,id_eq,norm_div,
      div_le_iff₀ (a' _ (safe_sub h.pos t)),← dist_eq_norm,← dist_eq_norm,dist_comm (post g i z)]
    exact q _ t) m
  rw [e,dist_zero_right,show W x = Graphs.relative id g (post g i) x from rfl,Graphs.relative,id_eq,norm_div,
    ← mul_div_assoc,div_lt_iff₀ (a' _ (inner_sub h.pos m)),one_mul,
    ← dist_eq_norm,← dist_eq_norm,dist_comm (post g i x)] at d
  exact d

public lemma pair (l : i < n) (v : j < n)
    (s : dist (post g i a) a ≤ 10^200*dist (post g i a) (post g j a))
    (t : dist (post g j a) a ≤ 10^200*dist (post g i a) a)
    (m : x ∈ ball a (innerRadius R)) : 10^40 * dist x (g x) < dist (g x) (post g i x) := by
  have p := dist_pos.mpr (h.off l _ (mem_ball_self h.pos))
  have k : i ≠ j := by
    rintro rfl
    rw [dist_self,mul_zero] at s
    exact p.not_ge s
  apply h.centered l m
  intro z b
  have g₁ := Preimages.factor h.pos (h.parameter l v k) (h.diff v l k.symm)
    (by norm_num : (1:ℝ) ≤ 10^200) (by rw [id_eq,dist_comm a,dist_comm (post g j a)]; exact s) b
  have g₂ := Preimages.factor h.pos (h.compare_small v l k.symm)
    (fun y hy ↦ (h.sep l y hy).symm) (by norm_num : (1:ℝ) ≤ 10^201) (by
      rw [h.base,dist_comm a]
      linarith only [p,t,dist_triangle_right (post g j a) (post g i a) a]) b
  rw [id_eq] at g₁
  linarith only [g₁,g₂,dist_triangle z (post g i z) (g z),dist_comm (post g i z) (g z),
    dist_nonneg (x:=g z) (y:=post g i z)]

end Based

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
