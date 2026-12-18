module

public import MandelbrotArea.SurgeryRayProductComparison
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
# The weighted count at a freely chosen radius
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


@[expose] public def base (m : ℕ) := Real.log (((m:ℝ)+1)^3*10^34)

public lemma cost_bound (p : 0 < t) (q : t ≤ d) (a : 1 ≤ L)
    (h : total c m d (Double.nearby c m 4 (L*d)) ≤ A)
    (k : 1 ≤ B) (l : L*A ≤ B) (b : base m + 2*Real.log (d/t)*A ≤ B) :
    Layer.cost c (cap d t A) m (L*d) ≤ B := by
  refine max_le (max_le k ?_) ?_
  · rw [cap,← mul_assoc,Real.log_mul (by positivity) (by positivity),Real.log_exp]
    exact b
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (zero_le_one.trans a)).trans l)
  rw [total,total,Finset.mul_sum]
  exact Finset.sum_le_sum (fun G _ ↦ charge_scale c _ (p.le.trans q) a G)

namespace Segment
variable {I J : Finset (↑components)} (u : Segment c H x d t)
include u

public lemma scale (a : 1 ≤ L)
    (h : total c (4*period H) d (Double.nearby c (4*period H) 4 (L*d)) ≤ A)
    (r : 1 ≤ B) (l : L*A ≤ B) (b : base (4*period H) + 2*Real.log (d/t)*A ≤ B) :
    L*d ≤ 10^17*B*t := by
  have p := u.positive
  have q := u.pos
  have g := one_pos.trans_le a
  have v : d ≤ L*d := le_mul_of_one_le_left p.le a
  let S := 10^14*B*t/(L*d)
  have w : S*(L*d) = 10^14*B*t := div_mul_cancel₀ _ (by positivity)
  have f := u.cost v h (cost_bound q u.small a h r l b) w
  have y := mul_le_mul_of_nonneg_right f (mul_nonneg g.le p.le)
  rw [add_mul,show 8*t/d * A * (L*d) = 8*(L*A)*t by field_simp] at y
  linarith only [w,y,mul_le_mul_of_nonneg_right l q.le,
    mul_nonneg (zero_le_one.trans r) q.le]

public lemma mass (a : d ≤ R) :
    1 ≤ total c (4*period H) d (Double.nearby c (4*period H) 4 R) := by
  have p := u.positive
  have b : H ∈ Double.nearby c (4*period H) 4 R :=
    Circuit.mem_near.mpr ⟨u.nearest.1,by linarith only [a,p,u.distance]⟩
  refine le_trans ?_ (charge_le p.le b)
  rw [Crowd.charge,times,Nat.mul_div_cancel _ (period_pos H),u.distance,div_self p.ne']
  norm_num
  have j := log_lower zero_le_one
  norm_num at j
  linarith only [j]

public theorem count (a : 1 ≤ L) (b : base (4*period H) ≤ L) (j : 2*Real.log (d/t) ≤ L) :
    d ≤ 2*10^17 * total c (4*period H) d (Double.nearby c (4*period H) 4 (L*d)) * t := by
  let A := total c (4*period H) d (Double.nearby c (4*period H) 4 (L*d))
  have h : 1 ≤ A := u.mass (le_mul_of_one_le_left u.positive.le a)
  have k : 1 ≤ L*A := one_le_mul_of_one_le_of_one_le a h
  have v := u.scale a (le_refl A) (B:=2*(L*A))
    (by linarith only [k]) (by linarith only [k]) (by
      linarith only [b,mul_le_mul_of_nonneg_right j (zero_le_one.trans h),
        le_mul_of_one_le_right (zero_le_one.trans a) h])
  apply le_of_mul_le_mul_left _ (one_pos.trans_le a)
  change L*d ≤ L*(2*10^17*A*t)
  linarith only [v]

end Segment

end RayProduct

end
end MandelbrotArea.Periods.Surgery
