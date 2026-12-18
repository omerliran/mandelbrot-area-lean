module

public import MandelbrotArea.SurgeryParabolaBoundary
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
# The linear period bound from the interior disk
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


public theorem Reach.price (v₀ : Reach H z t T) (s : c ∉ attracting) :
    ∃ G : ↑components, dist (along H z t) (central G).val ≤ t-t^2/(256*T) ∧
      period G * Edge.radius H ≤ 10^20*T*period H := by
  obtain ⟨b,h,e⟩ := v₀.boundary s
  have p := v₀.pos
  have q := p.trans_le v₀.small
  have r : t/(256*T) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [v₀.small,q]
  obtain ⟨G,d,w⟩ := Tangent.location h v₀.positive ball_infDist_compl_subset e
    (by positivity : 0 < t/(256*T)) r
  refine ⟨G,?_,?_⟩
  · have a : insideRadius H z t ≤ t := by
      rw [v₀.contact]
      exact sub_le_self _ (by positivity)
    have f := d.trans (mul_le_mul_of_nonneg_left a (by positivity))
    rw [div_mul_eq_mul_div,← sq] at f
    have v : t^2/(128*T) = 2*(t^2/(256*T)) := by field_simp; ring
    rw [v₀.contact,v] at e
    linarith only [e,f,dist_triangle (along H z t) b (central G).val]
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at w
  linarith only [w,mul_le_mul_of_nonneg_left (Profile.depth v₀.toProfile)
    (Nat.cast_nonneg (α:=ℝ) (period G)),mul_nonneg q.le (Nat.cast_nonneg (α:=ℝ) (period H))]

public structure Step (c : ℂ) (H G : ↑components) (T : ℝ) : Prop where
  gain : dist c (central G).val + (Edge.radius H)^2/(1024*T) ≤ dist c (central H).val
  displacement : dist (central H).val (central G).val ≤ 2*T
  period_bound : period G * Edge.radius H ≤ 10^20*T*period H

public lemma progress (v₀ : Reach H z t T) (s : c ∉ attracting)
    (d : dist c (along H z t) = dist c (central H).val - t) :
    ∃ G : ↑components, Step c H G T := by
  obtain ⟨G,e,k⟩ := v₀.price s
  have p := v₀.pos.trans_le v₀.small
  have l := Edge.pos H
  have a : (Edge.radius H)^2/(1024*T) ≤ t^2/(256*T) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ l.le v₀.large 2) p.le]
  refine ⟨G,?_,?_,k⟩
  · linarith only [a,e,d,dist_triangle c (along H z t) (central G).val]
  have f := Cone.distance H v₀.unit v₀.pos.le
  rw [Cone.start,dist_comm] at f
  linarith only [f,e,v₀.small,show 0 ≤ t^2/(256*T) by positivity,
    dist_triangle (central H).val (along H z t) (central G).val]

end Parabola

end
end MandelbrotArea.Periods.Surgery
