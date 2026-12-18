module

public import MandelbrotArea.SurgeryRayProductBlock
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
# Harnack comparison between two points inside the reference ball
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


public theorem shift (u : Geometry c n R 4 B) (s : c ∉ attracting)
    (a : 1 ≤ C) (l : Real.log (((n:ℝ)+1)^3*C) ≤ 4*B)
    (k : A*R = B*t) (v : t ≤ R) (w : dist x c ≤ R) (h : dist x y = t)
    (b : ‖Crowd.outside c n n (8*R) x‖ ≤ C) :
    ‖Crowd.outside c n n (8*R) y‖ ≤ Real.exp (264*A) *
      ‖Crowd.outside c n n (8*R) x‖ := by
  have p := u.positive
  have r : t < 3*R := by linarith only [p,v]
  have e : 0 ≤ t := h ▸ dist_nonneg
  have q := nonneg_of_mul_nonneg_left (k.ge.trans' (mul_nonneg (zero_le_one.trans u.large) e)) p
  have m : ball x (3*R) ⊆ ball c (4*R) := by
    intro z j
    rw [mem_ball]
    linarith only [mem_ball.mp j,w,dist_triangle z x c]
  rw [show 8*R = 2*(4*R) by ring] at b ⊢
  refine Cluster.shift (by positivity : 0 < 3*R)
    (show 0 < fee n 4 B by unfold fee; positivity)
    (u.fee_large a) (fun z _ ↦ outside_analytic _ _ _ _ z)
    (fun z j ↦ u.minimum s le_rfl (outside_analytic _ _ _ _) (split s le_rfl _) (m j))
    b (by rwa [mem_ball,dist_comm,h]) ?_
  rw [h]
  linarith only [mul_le_mul_of_nonneg_right (u.estimate a l) e,k,
    mul_le_mul_of_nonneg_left v q]

@[expose] public def cap (d t A : ℝ) := 10^34 * Real.exp (2*Real.log (d/t)*A)

public lemma cap_large (p : 0 < t) (q : t ≤ d) (v : 0 ≤ A) : 1 ≤ cap d t A := by
  have l := Real.log_nonneg ((one_le_div p).mpr q)
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp (by positivity))

namespace Segment
variable {I J : Finset (↑components)} (u : Segment c H x d t)
include u

public lemma local_bound (p : 0 < R)
    (l : total c (4*period H) d (Double.nearby c (4*period H) 4 R) ≤ A) :
    total c (4*period H) d (Layer.disk c (4*period H) R) ≤ A := by
  have y : Layer.disk c (4*period H) R ⊆ Double.nearby c (4*period H) 4 R := by
    intro V w
    obtain ⟨j,s⟩ := Circuit.mem_near.mp w
    exact Circuit.mem_near.mpr ⟨j,by linarith only [s,p]⟩
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg y
    (fun G _ _ ↦ charge_nonneg c _ u.positive.le G)) l

public theorem exterior (v : d ≤ R)
    (l : total c (4*period H) d (Double.nearby c (4*period H) 4 R) ≤ A)
    (k : Layer.cost c (cap d t A) (4*period H) R ≤ B) (e : C*R = 10^14*B*t) :
    ‖Crowd.outside c (4*period H) (4*period H) (8*R) (central H).val‖ ≤
      Real.exp (264*C) * ‖Crowd.outside c (4*period H) (4*period H) (8*R) x‖ := by
  have y := u.positive.trans_le v
  have j := u.distance.le.trans v
  have f := u.local_bound y l
  have a := (total_nonneg c _ u.positive.le _).trans f
  have w := (Layer.cost_one _ _ _ _).trans k
  refine shift (Layer.geometry u.outside y u.nearest.1 j k) u.outside
    (cap_large u.pos u.small a) ?_ e (u.small.trans v) ?_ u.step (u.upper f)
  · linarith only [w,(Layer.cost_log _ _ _ _).trans k]
  rw [dist_comm,u.radial]
  linarith only [u.pos,v]

end Segment

end RayProduct

end
end MandelbrotArea.Periods.Surgery
