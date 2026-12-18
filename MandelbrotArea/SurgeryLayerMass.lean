module

public import MandelbrotArea.SurgeryLayerWide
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
# Comparison at a wide radius costs only the total multiplicity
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


namespace Wide

variable (u : Wide c C n r R)
include u

public lemma radius_le : 2*r ≤ R := by linarith only [u.large,u.pos]

public lemma loss (v : d ≤ 2*r) : Layer.loss c C n R d ≤ size c n R := by
  have q := u.radius
  have h := le_mul_of_one_le_right q.le u.nonempty
  have k := zero_le_one.trans (cost_one c C n R)
  rw [Layer.loss,← mul_div_assoc,div_le_iff₀ q]
  linarith only [u.bound,mul_le_mul_of_nonneg_right v k,q,h]

public lemma remainder (v : dist c (central H).val ≤ 2*r) (J : Finset (↑components)) :
    Layer.remainder c C n R H J ≤ 3 * size c n R := by
  have p := u.pos
  have q := u.radius
  have w : disk c n R \ J ⊆ Double.nearby c n 4 R := by
    intro G h
    obtain ⟨j,d⟩ := Circuit.mem_near.mp (show G ∈ Circuit.near c n (8*R) from
      (Finset.mem_sdiff.mp h).1)
    exact Circuit.mem_near.mpr ⟨j,by linarith only [d,q]⟩
  have y : Crowd.total c n (dist c (central H).val) (disk c n R \ J) ≤
      2 * mass n (disk c n R \ J) := by
    unfold Crowd.total mass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro G h
    have k := u.free G (Circuit.mem_near.mp (w h)).1
    have b := p.trans_le k
    have m := (div_le_iff₀ b).mpr (v.trans (by linarith only [k] : 2*r ≤
      2*dist c (central G).val))
    have j := Real.log_le_sub_one_of_pos (show 0 < 1+dist c (central H).val /
      dist c (central G).val by positivity)
    rw [Crowd.charge,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [m,j]) (times_nonneg n G)
  have a : mass n (disk c n R \ J) ≤ size c n R := mass_le n w
  rw [Layer.remainder]
  linarith only [u.loss v,y,a]

end Wide

end Layer

end
end MandelbrotArea.Periods.Surgery
