module

public import MandelbrotArea.SurgeryLayerMass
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
# Every sufficiently heavy ball near the inner edge yields an actual chart
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Layer

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d : ℝ}


@[expose] public def ballMass (n : ℕ) (H : ↑components) (r A : ℝ) :=
  mass n (Circuit.near (central H).val n (Real.exp (-(6*A))*r))

namespace Wide

variable (u : Wide c C n r R)
include u

public lemma packet (v : dist c (central H).val ≤ 2*r) (t : period H ≤ n) (m : 0 ≤ A) :
    Packet c H (disk c n R)
      (Circuit.near (central H).val n (Real.exp (-(6*A))*r)) (3*A) := by
  have p := u.pos
  refine ⟨Circuit.mem_near.mpr ⟨t,by rw [dist_self]; positivity⟩,?_,?_⟩
  · intro G h
    obtain ⟨l,w⟩ := Circuit.mem_near.mp h
    have y := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
      (show -(6*A) ≤ 0 by linarith only [m])) p.le
    exact Circuit.mem_near.mpr ⟨l,by
      linarith only [w,y,v,u.radius_le,p,dist_triangle c (central H).val (central G).val]⟩
  intro G h
  obtain ⟨l,w⟩ := Circuit.mem_near.mp h
  rw [show 2*(3*A) = 6*A by ring]
  exact w.trans (mul_le_mul_of_nonneg_left (u.free G l) (Real.exp_pos _).le)

public theorem contact (s : c ∉ attracting) (a : 1 ≤ C) (l : Low c C n)
    (v : dist c (central H).val ≤ 2*r) (t : period H ≤ n)
    (m : 0 ≤ A) (b : size c n R ≤ A * ballMass n H r A) :
    dist c (central H).val * jac H ≤ C * Real.exp (3*A) := by
  apply (u.packet v t m).contact s a l t (v.trans u.radius_le) (by positivity)
  apply (u.remainder v _).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left b (by norm_num)

public theorem chart (s : c ∉ attracting) (a : 1 ≤ C) (l : Low c C n)
    (v : dist c (central H).val ≤ 2*r) (t : period H ≤ n)
    (m : 0 ≤ A) (b : size c n R ≤ A * ballMass n H r A) :
    Distortion.Chart c H (1/(4*(C*Real.exp (3*A)))) (16*π) :=
  chart_at_center s (mul_pos (one_pos.trans_le a) (Real.exp_pos _)) (u.contact s a l v t m b)

end Wide

end Layer

end
end MandelbrotArea.Periods.Surgery
