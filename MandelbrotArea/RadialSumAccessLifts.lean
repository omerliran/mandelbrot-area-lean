module

public import MandelbrotArea.RadialSumAccessComponent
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

/-!
# A common logarithmic increment for an inverse tower
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Access
open Julia Expansion Separation
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h : ℕ}
  {r R t s d ε M₀ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ}

/-- A continuous root of unity on a connected region is constant. -/
public lemma fixed_power (a : IsPreconnected S) (b : ContinuousOn f S)
    (m : 0 < n) (h : ∀ z ∈ S, f z ^ n = 1)
    (p : x ∈ S) (q : y ∈ S) : f x = f y := by
  have E : (f '' S).Finite := (Polynomial.nthRootsFinset n (1:ℂ)).finite_toSet.subset (by
    rintro _ ⟨z,l,rfl⟩
    exact (Polynomial.mem_nthRootsFinset m _).mpr (h z l))
  exact ((a.image _ b).isDiscrete_iff_subsingleton.mp E.isDiscrete)
    ⟨_,p,rfl⟩ ⟨_,q,rfl⟩

/-- Equality of two continuous lifts under a positive power map. -/
public lemma power_unique (a : IsPreconnected S) (b : ContinuousOn f S)
    (e : ContinuousOn g S) (m : 0 < n) (u : ∀ z ∈ S, g z ≠ 0)
    (h : ∀ z ∈ S, f z ^ n = g z ^ n)
    (p : x ∈ S) (q : y ∈ S) (v : f x = g x) : f y = g y := by
  have E := fixed_power (f:=fun z ↦ f z/g z) a (b.div e u) m (fun z l ↦ by
    rw [div_pow,h z l,div_self (pow_ne_zero _ (u z l))]) q p
  rw [v,div_self (u x p)] at E
  exact (div_eq_one_iff_eq (u y q)).mp E

/-- Locally all the lifts have compatible changes of logarithm. -/
public lemma local_logs (o : IsOpen S) (e : 0 < n)
    (a : ∀ i, ContinuousOn (Y i) S)
    (b : ∀ i, ∀ z ∈ S, Y i z ≠ 0)
    (h : ∀ i, ∀ z ∈ S, Y i z ^ (n^i) = Y 0 z) (p : x ∈ S) :
    ∀ᶠ y in 𝓝 x, ∃ A : ℂ, ∀ i, Y i y = Y i x * Complex.exp (A/(n:ℂ)^i) := by
  let w z := Y 0 z / Y 0 x
  have j : ContinuousAt w x := ((a 0).continuousAt (o.mem_nhds p)).div_const _
  have v : w x = 1 := div_self (b 0 x p)
  obtain ⟨r,q,t⟩ := Metric.mem_nhds_iff.mp (inter_mem (o.mem_nhds p)
    (j (Complex.isOpen_slitPlane.mem_nhds (show w x ∈ Complex.slitPlane by
      rw [v]; exact Complex.one_mem_slitPlane))))
  have d : ball x r ⊆ S := t.trans inter_subset_left
  have l : ContinuousOn (fun z ↦ Complex.log (w z)) (ball x r) := by
    intro z m
    exact (continuousAt_clog (show w z ∈ Complex.slitPlane from (t m).2)).comp_continuousWithinAt
      (((a 0).mono d).div_const _ z m)
  filter_upwards [ball_mem_nhds _ q] with y g
  refine ⟨Complex.log (w y),?_⟩
  intro i
  let f z := Y i x * Complex.exp (Complex.log (w z)/(n:ℂ)^i)
  apply power_unique (g:=f) (convex_ball _ _).isPreconnected ((a i).mono d)
    (continuousOn_const.mul (l.div_const _).cexp) (show 0 < n^i by positivity)
    (fun _ _ ↦ mul_ne_zero (b i x p) (Complex.exp_ne_zero _)) _ (mem_ball_self q) g
  · simp [f,v]
  intro z m
  have k := d m
  unfold f
  rw [mul_pow,h i z k,h i x p,← Complex.exp_nat_mul,Nat.cast_pow,
    mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr e.ne') : (n:ℂ)^i ≠ 0),Complex.exp_log
      (show w z ≠ 0 from div_ne_zero (b 0 z k) (b 0 x p))]
  exact (mul_div_cancel₀ _ (b 0 x p)).symm

end Access

end
end MandelbrotArea.Periods.Renorm
