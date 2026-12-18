module

public import MandelbrotArea.SurgeryPrefixShift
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
# Testing the complete-cycle product at an interior point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Prefix

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open RayProduct

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}


public structure Test (c : ℂ) (n : ℕ) (H : ↑components) (x : ℂ) : Prop where
  radial : dist c x = dist c (central H).val - RayProduct.offset H
  step : dist x (central H).val = RayProduct.offset H
  bound : ‖dyn x (complete n H)‖ ≤ 10^34
  near : ∀ G : ↑components, period G ≤ n →
    dist c (central H).val ≤ 2*dist c (central G).val
  comparison : ∀ G : ↑components, period G ≤ n →
    dist (central H).val (central G).val ≤
      (1+8*RayProduct.offset H/dist c (central G).val)*dist x (central G).val

public lemma cycles (k : ℕ) (u : Parabola.Profile H z T) (q : T = 10^12*Edge.radius H) :
    ‖dyn (Cone.along H z T) (k*period H)‖ ≤ 10^34 := by
  have p := u.pos
  have y := u.retained 1 one_pos le_rfl
  rw [one_pow,mul_one] at y
  obtain ⟨h,e⟩ := Tangent.inside (y (mem_ball_self (by linarith only [p])))
  have l := Flow.cycles H h k
  rw [e] at l
  have k₀ : 1 ≤ 10^16 * (1-‖Tangent.mark H (Cone.along H z T)‖) := by
    have t := u.depth
    rw [Tangent.depth] at t
    apply le_of_mul_le_mul_left _ (Edge.pos H)
    have a := mul_nonneg (Edge.pos H).le (sub_nonneg.mpr h.le)
    rw [q] at t a ⊢
    linarith only [t,a]
  have b := pow_le_one₀ (by linarith only [norm_nonneg (Tangent.mark H (Cone.along H z T))] :
      0 ≤ 1-(1-‖Tangent.mark H (Cone.along H z T)‖)/2) (by linarith only [h]) (n:=k)
  linarith only [l,b,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one k₀ 2)
    (norm_nonneg (dyn (Cone.along H z T) (k*period H)))]


public theorem nearest (s : c ∉ attracting) (h : Cluster.Nearest c n H)
    (k : 10^34 ≤ times n H) :
    ∃ x, Test c n H x := by
  have p := offset_pos H
  have q := RayProduct.separation s h k
  obtain ⟨z,v,e⟩ := Cone.direction s H
  refine ⟨Cone.along H z (RayProduct.offset H),?_,?_,?_,?_,?_⟩
  · simpa only [e] using Cone.distance H v (by linarith only [p,q] :
      RayProduct.offset H ≤ dist c (central H).val)
  · simpa only [Cone.start,sub_zero] using Cone.distance H v p.le
  · apply cycles (n/period H) (T:=RayProduct.offset H) _ rfl
    refine retained s h ?_ (by linarith only [p,q]) ?_ v e
    · rw [RayProduct.offset]
      linarith only [Edge.pos H]
    linarith only [(period_bound k).2,
      mul_nonneg p.le (Nat.cast_nonneg (α:=ℝ) (period H))]
  · intro G j
    linarith only [h.2 G j,center_dist_pos s G]
  intro G j
  refine (RayProduct.ratio p q v e (h.2 G j)).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add_right
    (div_le_div_of_nonneg_right (by linarith only [p]) dist_nonneg) _) dist_nonneg

end Prefix

end
end MandelbrotArea.Periods.Surgery
