module

public import MandelbrotArea.SurgeryRayProductShift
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
# A positive cost for moving from a nearest center into its retained disk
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


namespace Segment
variable {I J : Finset (↑components)} (u : Segment c H x d t)
include u

public lemma endpoint (w : H ∈ Layer.disk c (4*period H) R) :
    ‖dyn x (4*period H)‖ = (t/d)^4 *
      ‖Cluster.block c (4*period H) ((Layer.disk c (4*period H) R).erase H) x‖ *
        ‖Crowd.outside c (4*period H) (4*period H) (8*R) x‖ := by
  rw [Crowd.split u.outside le_rfl (8*R),norm_mul,← Layer.disk,Cluster.block,
    ← Finset.mul_prod_erase _ _ w,norm_mul,Cluster.piece_norm,u.step,u.distance,
    Nat.mul_div_cancel _ (period_pos H)]
  rfl

public lemma center (w : H ∈ Layer.disk c (4*period H) R) :
    (t*jac H)^4 = (t/d)^4 *
      ‖Cluster.block c (4*period H) ((Layer.disk c (4*period H) R).erase H) (central H).val‖ *
        ‖Crowd.outside c (4*period H) (4*period H) (8*R) (central H).val‖ := by
  have q := Energy.full u.outside w
  rw [Nat.mul_div_cancel _ (period_pos H),Nat.mul_mod_left,
    show dyn (central H).val 0 = 1 by rfl,norm_one,mul_one,u.distance] at q
  rw [Layer.disk,mul_assoc,← q,← mul_pow,← mul_assoc,div_mul_cancel₀ _ u.positive.ne']

public theorem compare (v : d ≤ R)
    (l : total c (4*period H) d (Double.nearby c (4*period H) 4 R) ≤ A)
    (k : Layer.cost c (cap d t A) (4*period H) R ≤ B) (e : C*R = 10^14*B*t) :
    (t*jac H)^4 ≤ Real.exp (8*t/d * A + 264*C) * ‖dyn x (4*period H)‖ := by
  have p := u.positive.trans_le v
  have w : H ∈ Layer.disk c (4*period H) R :=
    Circuit.mem_near.mpr ⟨u.nearest.1,by linarith only [p,v,u.distance]⟩
  have y := u.lower (u.local_bound p l)
  have q := u.exterior v l k e
  rw [u.center w,u.endpoint w,Real.exp_add]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left y (by positivity)) q
    (norm_nonneg _) (by positivity)) ?_
  exact le_of_eq (by ring)

public theorem cost (v : d ≤ R)
    (l : total c (4*period H) d (Double.nearby c (4*period H) 4 R) ≤ A)
    (k : Layer.cost c (cap d t A) (4*period H) R ≤ B) (e : C*R = 10^14*B*t) :
    1/2 ≤ 8*t/d * A + 264*C := by
  have b := (pow_le_pow_left₀ (by norm_num) u.size 4).trans (u.compare v l k e)
  have r := b.trans (mul_le_mul_of_nonneg_left u.bound (Real.exp_pos _).le)
  have j := log_lower zero_le_one
  norm_num at j
  refine j.trans ?_
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith only [r]

end Segment

end RayProduct

end
end MandelbrotArea.Periods.Surgery
