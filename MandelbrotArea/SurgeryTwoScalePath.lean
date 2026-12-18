module

public import MandelbrotArea.SurgeryPreviousGap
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
# A complete cycle prefix evaluated at the full inward disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace TwoScale

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open Prefix (complete complete_le burden)
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}

public structure Path (c : ℂ) (n : ℕ) (H : ↑components) (R T : ℝ) : Prop where
  outside : c ∉ attracting
  nearest : Cluster.Nearest c n H
  old : 10^34 ≤ times n H
  pos : 0 < R
  large : 1 ≤ T
  small : R ≤ 2*dist c (central H).val
  margin : R ≤ T*(R-dist c (central H).val)

namespace Path
variable (P₀ : Path c n H R T)
include P₀

public lemma distance : reach n H ≤ dist c (central H).val :=
  (Shell.eligible P₀.outside P₀.nearest P₀.old).distance

public lemma closer : dist c (central H).val < R :=
  sub_pos.mp (pos_of_mul_pos_right (P₀.pos.trans_le P₀.margin) (zero_le_one.trans P₀.large))

public lemma support : Strip.Local c n R (Strip.weight c n R) :=
  Strip.local_data P₀.outside P₀.nearest P₀.closer.le

public lemma retained (v : ‖z‖ = 1) (e : Cone.along H z (dist c (central H).val) = c) :
    Parabola.Profile H z (reach n H) := by
  refine RayProduct.retained P₀.outside P₀.nearest ?_ P₀.distance
    (chosen P₀.nearest.1).2 v e
  rw [reach]
  linarith only [Edge.pos H,mul_le_mul_of_nonneg_right P₀.old (Edge.pos H).le]

public theorem point :
    ∃ y, dist c y = dist c (central H).val-reach n H ∧
      dist y (central H).val = reach n H ∧ ‖dyn y (complete n H)‖ ≤ 64*(times n H)^2 := by
  obtain ⟨z,v,e⟩ := Cone.direction P₀.outside H
  have u := P₀.retained v e
  have p := u.pos
  refine ⟨Cone.along H z (reach n H),?_,?_,?_⟩
  · simpa only [e] using Cone.distance H v P₀.distance
  · simpa only [Cone.start,sub_zero] using Cone.distance H v p.le
  have y := u.retained 1 one_pos le_rfl
  rw [one_pow,mul_one] at y
  obtain ⟨h,w⟩ := Tangent.inside (y (mem_ball_self (by linarith only [p])))
  have l := Flow.cycles H h (n/period H)
  rw [w,show n / period H * period H = complete n H from rfl] at l
  have k : 1 ≤ times n H*(1-‖Tangent.mark H (Cone.along H z (reach n H))‖) := by
    have t := u.depth
    rw [Tangent.depth] at t
    rw [reach] at t ⊢
    apply le_of_mul_le_mul_left _ (Edge.pos H)
    linarith only [t,Edge.pos H]
  have b := pow_le_one₀ (by linarith only [norm_nonneg (Tangent.mark H
      (Cone.along H z (reach n H)))] :
      0 ≤ 1-(1-‖Tangent.mark H (Cone.along H z (reach n H))‖)/2)
    (by linarith only [h]) (n:=n/period H)
  have g := sq_nonneg (times n H)
  linarith only [mul_le_mul_of_nonneg_left l g,mul_le_mul_of_nonneg_left b g,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one k 2)
      (norm_nonneg (dyn (Cone.along H z (reach n H)) (complete n H)))]

end Path

end TwoScale

end
end MandelbrotArea.Periods.Surgery
