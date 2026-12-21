module

public import MandelbrotArea.RadialSumPackingJoint
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Bound

/-!
# The exponentiated logarithm error tends to one
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Packing
open MandelbrotArea.Periods.Renorm.Access
open Julia Expansion
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h P Q : ℕ}
  {r R t s d ε M₀ B D C δ τ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ} {W : ℕ → ℂ}

/-- The logarithmic change with the multiplier contribution removed. -/
@[expose] public def remainder (f g G : ℂ → ℂ) (m h : ℕ) (W : ℕ → ℂ) (n : ℕ) (z : ℂ) :=
  total (f z) (g z) m h W n - (h:ℂ)*G z

public lemma joint_product (A : Family m f g F) (u : Rays m h W f g)
    (b : x ∈ ball (0:ℂ) 1) :
    Tendsto (fun y : ℕ × ℂ ↦ Complex.exp (total (f y.2) (g y.2) m h W y.1))
      (atTop ×ˢ 𝓝 x) (𝓝 (F x ^ h)) := by
  have t := tendsto_finsetProd (f:=fun j (y : ℕ × ℂ) ↦
    secant (f y.2) (X (f y.2) m W (y.1+1) 0 j) (g y.2) m) (a:=fun _ ↦ F x)
    (Finset.range h) (fun j _ ↦ joint_secant A u b j)
  simp only [Finset.prod_const,Finset.card_range] at t
  have d : Tendsto (Prod.snd : ℕ × ℂ → ℂ) (atTop ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  apply t.congr'
  filter_upwards [d.eventually (isOpen_ball.mem_nhds b)] with y a
  exact ((state_at A u a).product _).symm

public lemma joint_error (A : Family m f g F) (u : Rays m h W f g)
    (b : x ∈ ball (0:ℂ) 1) (d : ContinuousOn G (ball 0 1))
    (l : ∀ z ∈ ball (0:ℂ) 1, Complex.exp (G z) = F z) :
    Tendsto (fun y : ℕ × ℂ ↦ Complex.exp (remainder f g G m h W y.1 y.2))
      (atTop ×ˢ 𝓝 x) (𝓝 1) := by
  have t : Tendsto (Prod.snd : ℕ × ℂ → ℂ) (atTop ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  have B := (((d.continuousAt (isOpen_ball.mem_nhds b)).tendsto.comp t).const_mul (h:ℂ)).cexp
  have k := (joint_product A u b).div B (Complex.exp_ne_zero _)
  have a : F x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (A.repels _ b))
  rw [Complex.exp_nat_mul,l x b,div_self (pow_ne_zero _ a)] at k
  exact k.congr' (Eventually.of_forall fun y ↦ (Complex.exp_sub _ _).symm)

end Packing

end
end MandelbrotArea.Periods.Renorm
