module

public import MandelbrotArea.SurgeryConeDepth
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
# An unconditional closer center with gain, period and area bounds
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Cone

open Edge Tangent Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
variable {H G : ↑components} {D d α : ℝ}


public lemma Stop.price (u : Stop H z t) (s : c ∉ attracting) :
    ∃ G : ↑components, dist (along H z t) (central G).val ≤ 15*t/16 ∧
      period G * (Edge.radius H)^2 ≤ 10^17*t^2*period H := by
  obtain ⟨b,h,e⟩ := u.boundary s
  have p : 0 < 7*t/8 := by linarith only [u.pos]
  obtain ⟨G,d,v⟩ := Tangent.location h p u.disk e
    (by norm_num : 0 < (1/16:ℝ)) (by norm_num)
  refine ⟨G,?_,?_⟩
  · linarith only [u.pos,e,d,dist_triangle (along H z t) b (central G).val]
  have q := mul_le_mul_of_nonneg_left u.bound (Nat.cast_nonneg (α:=ℝ) (period G))
  linarith only [q,mul_le_mul_of_nonneg_left v (sq_nonneg t),
    mul_nonneg (sq_nonneg t) (Nat.cast_nonneg (α:=ℝ) (period H))]

public structure Advance (c : ℂ) (H G : ↑components) (t : ℝ) : Prop where
  pos : 0 < t
  small : t ≤ dist c (central H).val
  large : Edge.radius H ≤ 2*t
  gain : dist c (central G).val + t/16 ≤ dist c (central H).val
  step : dist (central H).val (central G).val ≤ 2*t
  price : period G * (Edge.radius H)^2 ≤ 10^17*t^2*period H
  area : t^2 * π ≤ 2*volume.real H.val

public theorem advance (s : c ∉ attracting) (H : ↑components) :
    ∃ G t, Advance c H G t := by
  obtain ⟨z,t,u,l,e⟩ := stop s H
  obtain ⟨G,d,q⟩ := u.price s
  refine ⟨G,t,u.pos,l,u.size,?_,?_,q,?_⟩
  · linarith only [e,d,dist_triangle c (along H z t) (central G).val]
  · have h := distance H u.unit u.pos.le
    rw [start,dist_comm] at h
    linarith only [h,d,u.pos,dist_triangle (central H).val (along H z t) (central G).val]
  have p : 0 < 7*t/8 := by linarith only [u.pos]
  linarith only [NeutralCycle.area_disk p u.disk,mul_nonneg (sq_nonneg t) Real.pi_pos.le]

end Cone

end
end MandelbrotArea.Periods.Surgery
