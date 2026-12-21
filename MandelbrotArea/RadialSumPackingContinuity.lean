module

public import MandelbrotArea.RadialSumPackingError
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
# Continuity of the logarithmic sums in the parameter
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

public lemma jump_cont (A : Family m f g F) (b : ‖w‖ = 1) (p : 0 < t) (q : t ≤ 1/2) :
    ContinuousOn (fun z ↦ jump (f z) (g z) w t) (ball 0 1) := by
  have r {s : ℝ} (j : 0 < s) : ContinuousOn (fun z ↦ path (f z) w s-g z) (ball 0 1) :=
    fun z a ↦ ((A.path_analytic a b j).sub (A.marked _ a)).continuousAt.continuousWithinAt
  have d : ContinuousOn (fun z ↦ change (f z) (g z) w t) (ball 0 1) :=
    (r (mul_pos p ratio_pos)).div (r p) fun _ a ↦ sub_ne_zero.mpr (A.path_ne a b p)
  exact (d.clog (fun _ a ↦ slit (A.connected _ a) b p q (A.body_mem a))).neg

public lemma remainder_cont (A : Family m f g F) (u : Rays m h W f g)
    (d : ContinuousOn G (ball 0 1)) :
    ∀ᶠ n in atTop, ContinuousOn (remainder f g G m h W n) (ball 0 1) := by
  filter_upwards [clear_late u.toAngles] with n b
  apply ContinuousOn.sub _ (continuousOn_const.mul d)
  apply continuousOn_finsetSum (f:=fun e z ↦ term (f z) (g z) m W n e)
  intro i _
  exact jump_cont A (u.unit i.2) (pow_pos ratio_pos _)
    (b.mono (index_le A.pos n i.1)).small

/-- Two continuous logarithms differ by a constant on a connected set. -/
public lemma log_unique (a : IsPreconnected S) (b : ContinuousOn f S)
    (c : ContinuousOn g S) (e : ∀ z ∈ S, Complex.exp (f z) = Complex.exp (g z))
    (u : x ∈ S) (v : y ∈ S) : f x - g x = f y - g y := by
  let L z := f z - g z
  have t : ContinuousOn L S := b.sub c
  have r z (h : z ∈ S) : Complex.exp (L z) = 1 := by
    unfold L
    rw [Complex.exp_sub,e z h,div_self (Complex.exp_ne_zero _)]
  apply a.induction₂ (fun x y ↦ L x = L y) _
    (fun _ _ _ _ _ _ ↦ Eq.trans) (fun _ _ _ _ ↦ Eq.symm) u v
  intro w j
  filter_upwards [(t w j).eventually (ball_mem_nhds _ Real.pi_pos),self_mem_nhdsWithin]
    with z d h
  have k := mem_ball.mp d
  rw [dist_eq_norm] at k
  obtain ⟨l,s⟩ := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt k)
  have E := Complex.log_exp l s.le
  rw [Complex.exp_sub,r z h,r w j,div_one,Complex.log_one] at E
  exact (sub_eq_zero.mp E.symm).symm

end Packing

end
end MandelbrotArea.Periods.Renorm
