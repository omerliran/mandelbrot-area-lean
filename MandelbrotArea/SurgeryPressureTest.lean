module

public import MandelbrotArea.SurgeryPressureCycles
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
# The radial pressure comparison through a full interval of displacements
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Pressure

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open Prefix (complete complete_le burden)
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}

open TwoScale (toll)


public structure Test (c : ℂ) (n : ℕ) (H : ↑components) (R T t : ℝ) (x : ℂ) : Prop where
  path : TwoScale.Path c n H R T
  scale : offset H ≤ t
  radial : dist c x = dist c (central H).val - t
  step : dist x (central H).val = t
  bound : ‖dyn x (complete n H)‖ ≤ (t*jac H)^4
  gained : ∀ G : ↑components, period G ≤ n →
    Real.exp (kernel c H G t/2)*dist (central H).val (central G).val ≤
      Real.exp (t/dist c (central H).val)*dist x (central G).val

public theorem test (p : TwoScale.Path c n H R T) (a : offset H ≤ t)
    (b : t ≤ reach n H) (j : 2*t ≤ dist c (central H).val) :
    ∃ x, Test c n H R T t x := by
  have w := (offset_pos H).trans_le a
  obtain ⟨z,v,e⟩ := Cone.direction p.outside H
  have y := (chosen p.nearest.1).2
  have h : Parabola.Profile H z t := by
    refine RayProduct.retained p.outside p.nearest ?_ (b.trans p.distance) ?_ v e
    · rw [offset] at a
      linarith only [a,Edge.pos H]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by norm_num))
      (Nat.cast_nonneg (α:=ℝ) (period H))).trans y
  refine ⟨Cone.along H z t,p,a,?_,?_,cycles a h n,fun G q ↦ chord w j v e (p.nearest.2 G q)⟩
  · simpa only [e] using Cone.distance H v (b.trans p.distance)
  simpa only [Cone.start,sub_zero] using Cone.distance H v w.le

namespace Test
variable (U₀ : Test c n H R T t x)
include U₀

public lemma positive : 0 < t := (offset_pos H).trans_le U₀.scale

public lemma outside : c ∉ attracting := U₀.path.outside

public lemma distance : 0 < dist c (central H).val := center_dist_pos U₀.outside H

public lemma mem : H ∈ Circuit.near c n R :=
  Circuit.mem_near.mpr ⟨U₀.path.nearest.1,U₀.path.closer.le⟩

end Test

end Pressure

end
end MandelbrotArea.Periods.Surgery
