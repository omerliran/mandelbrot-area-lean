module

public import MandelbrotArea.SurgeryPressureProduct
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
# The exact pressure comparison at a variable radial point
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


namespace Test
variable (U₀ : Test c n H R T t x)
include U₀

public lemma endpoint :
    ‖dyn x (complete n H)‖ = (t/dist c (central H).val)^(n/period H) *
      ‖Cluster.block c (complete n H) ((Circuit.near c n R).erase H) x‖ *
        ‖Crowd.outside c n (complete n H) R x‖ := by
  rw [Crowd.split U₀.outside (complete_le _ _) R,norm_mul,Cluster.block,
    ← Finset.mul_prod_erase _ _ U₀.mem,norm_mul,Cluster.piece_norm,U₀.step,Prefix.complete,
    Nat.mul_div_cancel _ (period_pos H)]
  rfl

public lemma initial :
    (t*jac H)^(n/period H) = (t/dist c (central H).val)^(n/period H) *
      ‖Cluster.block c (complete n H) ((Circuit.near c n R).erase H) (central H).val‖ *
        ‖Crowd.outside c n (complete n H) R (central H).val‖ := by
  rw [mul_assoc,← Prefix.factor U₀.outside U₀.mem,← mul_pow,← mul_assoc,
    div_mul_cancel₀ _ (center_dist_pos U₀.outside H).ne']

public theorem compare (q : ‖Crowd.outside c n (complete n H) R (central H).val‖ ≤
    Real.exp B * ‖Crowd.outside c n (complete n H) R x‖) :
    Real.exp (strength c n H R t)*(t*jac H)^(n/period H) ≤
      Real.exp (Strip.weight c n R*(t/dist c (central H).val) + B) * (t*jac H)^4 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left U₀.bound (Real.exp_pos _).le)
  rw [U₀.initial,U₀.endpoint,Real.exp_add]
  have p := U₀.positive
  have k := mul_le_mul_of_nonneg_left U₀.product
    (by positivity : 0 ≤ (t/dist c (central H).val)^(n/period H))
  apply le_trans _ (le_trans (mul_le_mul k q (norm_nonneg _) (by positivity)) _)
  · exact le_of_eq (by ring)
  exact le_of_eq (by ring)

end Test

end Pressure

end
end MandelbrotArea.Periods.Surgery
