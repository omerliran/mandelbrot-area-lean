module

public import MandelbrotArea.TileContacts
public import MandelbrotArea.AutomaticLevels
public import MandelbrotArea.InfiniteReturns
public import MandelbrotArea.CubicOrbit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Diameter of a quadratic image of a continuum
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

public lemma endpoints (h : IsCompact S) (p : S.Nonempty) :
    ∃ y ∈ S, ∃ z ∈ S, dist y z = diam S := by
  obtain ⟨⟨y,z⟩,⟨a,b⟩,w⟩ := (h.prod h).exists_isMaxOn (p.prod p)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨y,a,z,b,le_antisymm (dist_le_diam_of_mem h.isBounded a b) ?_⟩
  exact diam_le_of_forall_dist_le dist_nonneg fun u U v V ↦ w (show (u,v) ∈ S ×ˢ S from ⟨U,V⟩)

/-- Use only connectedness to find a point equidistant from both ends. -/
public lemma middle (p : IsConnected S) (a : y ∈ S) (b : z ∈ S) :
    ∃ w ∈ S, dist y z ≤ 2*dist y w ∧ dist y z ≤ 2*dist z w := by
  have F : Continuous fun w ↦ dist y w - dist z w :=
    (continuous_const.dist continuous_id).sub (continuous_const.dist continuous_id)
  obtain ⟨w,W,h⟩ := p.isPreconnected.intermediate_value a b F.continuousOn
    (show (0:ℝ) ∈ Icc (dist y y - dist z y) (dist y z - dist z z) by
      simp [dist_nonneg])
  have H := dist_triangle y w z
  rw [dist_comm w z] at H
  exact ⟨w,W,by linarith only [H,h],by linarith only [H,h]⟩

public lemma chord (c x y : ℂ) :
    dist (quad c x) (quad c y) = dist x y * ‖x+y‖ := by
  rw [dist_eq_norm,dist_eq_norm,quad,quad,add_sub_add_right_eq_sub,
    sq_sub_sq,mul_comm,norm_mul]

public lemma span_bound (h : IsCompact S) (p : IsConnected S)
    (g : MapsTo (quad c) S U) (u : Bornology.IsBounded U) :
    diam S ^ 2 ≤ 4*diam U := by
  obtain ⟨y,a,z,b,e⟩ := endpoints h p.nonempty
  obtain ⟨w,W,l,r⟩ := middle p a b
  have A := dist_le_diam_of_mem u (g a) (g W)
  have B₀ := dist_le_diam_of_mem u (g b) (g W)
  rw [chord] at A B₀
  have C : dist y z ≤ ‖y+w‖ + ‖z+w‖ := by
    simpa only [dist_eq_norm,add_sub_add_right_eq_sub] using norm_sub_le (y+w) (z+w)
  rw [← e]
  linarith only [A,B₀,mul_le_mul_of_nonneg_right l (norm_nonneg (y+w)),
    mul_le_mul_of_nonneg_right r (norm_nonneg (z+w)),
    mul_le_mul_of_nonneg_left C (show 0 ≤ dist y z from dist_nonneg)]

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
