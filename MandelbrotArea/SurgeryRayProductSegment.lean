module

public import MandelbrotArea.SurgeryRayProductFactor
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
# A protected evaluation point on a segment toward the parameter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace RayProduct

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T : ℝ}


public structure Segment (c : ℂ) (H : ↑components) (x : ℂ) (d t : ℝ) : Prop where
  outside : c ∉ attracting
  nearest : Cluster.Nearest c (4*period H) H
  distance : dist c (central H).val = d
  pos : 0 < t
  far : 2*t ≤ d
  step : dist x (central H).val = t
  radial : dist c x = d-t
  size : 10^11 ≤ t*jac H
  bound : ‖dyn x (4*period H)‖ ≤ 10^34
  comparison : ∀ G : ↑components, period G ≤ 4*period H →
    dist (central H).val (central G).val ≤
      (1+4*t/dist c (central G).val)*dist x (central G).val

public theorem segment_at (s : c ∉ attracting) (h : Cluster.Nearest c n H)
    (k : 10^34 ≤ times n H) :
    ∃ x : ℂ, Segment c H x (dist c (central H).val) (offset H) := by
  have q := offset_pos H
  have l := separation s h k
  have b := (period_bound k).1
  obtain ⟨z,v,e⟩ := Cone.direction s H
  refine ⟨Cone.along H z (offset H),
    s,⟨by omega,fun G r ↦ h.2 G (r.trans b)⟩,rfl,q,l,?_,?_,?_,value s h k v e,
    fun G r ↦ ratio q l v e (h.2 G (r.trans b))⟩
  · simpa only [Cone.start,sub_zero] using Cone.distance H v q.le
  · simpa only [e] using Cone.distance H v (by linarith only [q,l] :
      offset H ≤ dist c (central H).val)
  rw [offset]
  linarith only [(Edge.scales H).1]

namespace Segment
variable {I J : Finset (↑components)} (u : Segment c H x d t)
include u

public lemma positive : 0 < d := by linarith only [u.pos,u.far]

public lemma small : t ≤ d := by linarith only [u.pos,u.far]

public lemma outer (h : period G ≤ 4*period H) : d ≤ dist c (central G).val :=
  u.distance.ge.trans (u.nearest.2 G h)

public lemma factor (h : period G ≤ 4*period H) (m : ℕ) :
    ‖Cluster.piece c m G (central H).val‖ ≤
      Real.exp (8*t/d * charge c m d G) * ‖Cluster.piece c m G x‖ := by
  have b := u.outer h
  have k := (u.comparison G h).trans
    (mul_le_mul_of_nonneg_right (direct u.positive b u.pos) dist_nonneg)
  rw [Cluster.piece_norm,Cluster.piece_norm,Crowd.charge,times,mul_left_comm,Real.exp_nat_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right k dist_nonneg

public lemma inverse (h : period G ≤ 4*period H) (m : ℕ) :
    1 ≤ Real.exp (2*Real.log (d/t) * charge c m d G) * ‖Cluster.piece c m G x‖ := by
  rw [Cluster.piece_norm,Crowd.charge,times,mul_left_comm,Real.exp_nat_mul,← mul_pow]
  apply one_le_pow₀
  apply reciprocal u.pos u.small (u.outer h)
  rw [← u.radial]
  exact dist_triangle _ _ _

end Segment

end RayProduct

end
end MandelbrotArea.Periods.Surgery
