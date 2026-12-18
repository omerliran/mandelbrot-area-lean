module

public import MandelbrotArea.SurgeryParabolaDepth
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
# The first intersection with the quadratic radius profile
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Parabola

open Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
open Cone

variable {H G : ↑components} {T D d α β u : ℝ}


public structure Reach (H : ↑components) (z : ℂ) (t T : ℝ) : Prop extends Profile H z t where
  small : t ≤ T
  contact : Cone.insideRadius H z t = t-t^2/(128*T)

public lemma profile (w : ‖z‖ = 1) (p : 0 < t) (b : t ≤ T)
    (e : Cone.insideRadius H z t = t-t^2/(128*T))
    (k : ∀ s ∈ Icc 0 t, s-s^2/(128*T) ≤ Cone.insideRadius H z s) :
    Reach H z t T := by
  have r := p.trans_le b
  have l : Edge.radius H ≤ 2*t := by
    have h : insideRadius H z 0 ≤ insideRadius H z t + dist (along H z 0) (along H z t) :=
      infDist_le_infDist_add_dist
    rw [initial,e,dist_comm,Cone.distance H w p.le] at h
    linarith only [h,show 0 ≤ t^2/(128*T) by positivity]
  refine ⟨⟨w,p,l,?_⟩,b,e⟩
  intro u a d
  have h : t*u^2 ≤ t := mul_le_of_le_one_right p.le (pow_le_one₀ a.le d)
  have y : (t*u^2)*(1-u^2/128) ≤ t*u^2 - (t*u^2)^2/(128*T) := by
    rw [le_sub_comm,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ t*u^4)]
  exact (ball_subset_ball (y.trans (k _ ⟨by positivity,h⟩))).trans ball_infDist_compl_subset

public theorem cross (w : ‖z‖ = 1) (q : 0 ≤ d) (b : d ≤ T)
    (e : Cone.insideRadius H z d ≤ d-d^2/(128*T)) :
    ∃ t, t ≤ d ∧ Reach H z t T := by
  let f := fun s ↦ Cone.insideRadius H z s - (s-s^2/(128*T))
  have a : Continuous f := (Cone.radius_continuous H z).sub
    (continuous_id'.sub ((continuous_id'.pow 2).div_const _))
  have l : 0 < f 0 := by simpa [f,initial] using Edge.pos H
  obtain ⟨t,r,h,g,k⟩ := Cone.first_zero a l q (sub_nonpos.mpr e)
  exact ⟨t,h,profile w r (h.trans b) (sub_eq_zero.mp g) (fun s v ↦ sub_nonneg.mp (k s v))⟩

end Parabola

end
end MandelbrotArea.Periods.Surgery
