module

public import MandelbrotArea.SurgeryShellChord
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Complete cycle test in each exposed component
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shell

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}


namespace Eligible
variable (u₀ : Eligible c n H d)
include u₀

public lemma profile (p : 0 < T) (q : Edge.radius H ≤ 2*T)
    (b : T ≤ dist c (central H).val) (w : T ≤ reach n H)
    (v : ‖z‖ = 1) (e : Cone.along H z (dist c (central H).val) = c) :
    Parabola.Profile H z T := by
  refine ⟨v,p,q,?_⟩
  intro u a d
  have r : T*u^2 ≤ T := mul_le_of_le_one_right p.le (pow_le_one₀ a.le d)
  have l : T*u^2-(T*u^2)^2/(128*T) ≤ Cone.insideRadius H z (T*u^2) := by
    by_contra! y
    obtain ⟨t,j,k⟩ := Parabola.cross v (by positivity) r y.le
    obtain ⟨G,m⟩ := Parabola.progress k u₀.outside (by
      simpa only [e] using Cone.distance H v (j.trans (r.trans b)))
    exact u₀.impossible p w m
  have f : T*u^2*(1-u^2/128) = T*u^2-(T*u^2)^2/(128*T) := by field_simp
  rw [f]
  exact (ball_subset_ball l).trans ball_infDist_compl_subset

public theorem test : ∃ x, Prefix.Test c n H x := by
  have p := offset_pos H
  have q := u₀.far
  obtain ⟨z,v,e⟩ := Cone.direction u₀.outside H
  refine ⟨Cone.along H z (RayProduct.offset H),?_,?_,?_,?_,?_⟩
  · simpa only [e] using Cone.distance H v (by linarith only [p,q] :
      RayProduct.offset H ≤ dist c (central H).val)
  · simpa only [Cone.start,sub_zero] using Cone.distance H v p.le
  · apply Prefix.cycles (n/period H) (T:=RayProduct.offset H) _ rfl
    refine u₀.profile p ?_ (by linarith only [p,q]) ?_ v e
    · rw [RayProduct.offset]
      linarith only [Edge.pos H]
    rw [offset,reach]
    linarith only [Edge.pos H,mul_le_mul_of_nonneg_right u₀.old (Edge.pos H).le]
  · intro G j
    linarith only [u₀.near,u₀.positive,u₀.omitted G j]
  intro G j
  have b : dist c (central H).val-offset H/2 ≤ dist c (central G).val := by
    rw [offset]
    linarith only [u₀.depth,Edge.pos H,u₀.omitted G j]
  refine (Shell.ratio p q v e b).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add_right
    (div_le_div_of_nonneg_right (by linarith only [p]) dist_nonneg) _) dist_nonneg

end Eligible

end Shell

end
end MandelbrotArea.Periods.Surgery
