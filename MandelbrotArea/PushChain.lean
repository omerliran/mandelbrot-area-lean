module

public import MandelbrotArea.PushGain
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The finite inverse-derivative sum and its transfer equation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section


variable {a b c z w : ℂ} {i j n : ℕ} {R r t L A B : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H : ℂ → ℂ}

variable {X D : ℕ → ℂ}

/-- D consists of complex reciprocal dynamical derivatives. -/
public structure Orbit (c : ℂ) (n : ℕ) (X D : ℕ → ℂ) : Prop where
  start : D 0 = 1
  step : ∀ i < n, X (i+1) = quad c (X i)
  slope : ∀ i < n, D i = 2 * X i * D (i+1)

@[expose] public def poles (n : ℕ) (X D : ℕ → ℂ) (z : ℂ) :=
  ∑ i ∈ Finset.range n, D i / (z-X i)

@[expose] public def pushed (c : ℂ) (n : ℕ) (X D : ℕ → ℂ) (z : ℂ) :=
  ∑ i ∈ Finset.range n, (D (i+1) / (z-X (i+1)) - D (i+1) / (z-c))

@[expose] public def signed (n : ℕ) (D : ℕ → ℂ) :=
  ∑ i ∈ Finset.range (n+1), D i

@[expose] public def total (n : ℕ) (D : ℕ → ℂ) :=
  ∑ i ∈ Finset.range (n+1), ‖D i‖

public lemma atom_step (c b : ℂ) (h : z ≠ 0) (u : z ≠ a) (v : z ≠ -a) :
    (2*a*b)/(z-a) + (2*a*b)/(-z-a) =
      (2*z)^2 * (b/(quad c z - quad c a) - b/(quad c z - c)) := by
  have p := sub_ne_zero.mpr u
  have q : -z-a ≠ 0 := sub_ne_zero.mpr (fun x ↦ v (neg_eq_iff_eq_neg.mp x))
  have w : z^2-a^2 ≠ 0 := sub_ne_zero.mpr (fun e ↦ (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim u v)
  unfold quad
  rw [add_sub_add_right_eq_sub,add_sub_cancel_right]
  field_simp
  ring

namespace Orbit
variable (s : Orbit c n X D)
include s

public lemma regular (l : i ≤ n) : D i ≠ 0 := by
  induction i with
  | zero => simp [s.start]
  | succ i ih =>
    have h := ih (by omega)
    rw [s.slope i l] at h
    exact right_ne_zero_of_mul h

public theorem transfer : Sends c (poles n X D) (pushed c n X D) := by
  have u : ∀ᵐ z : ℂ ∂volume, ∀ i, z ≠ X i := ae_all_iff.mpr fun _ ↦ ae_different _
  have v : ∀ᵐ z : ℂ ∂volume, ∀ i, z ≠ -X i := ae_all_iff.mpr fun _ ↦ ae_different _
  filter_upwards [u,v,ae_different 0] with z a b l
  rw [poles,poles,← Finset.sum_add_distrib,pushed,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i m
  have k := Finset.mem_range.mp m
  rw [s.slope i k,s.step i k]
  exact atom_step _ _ l (a i) (b i)

public lemma error (z : ℂ) :
    poles n X D z + D n / z - pushed c n X D z =
      signed n D * (z-c)⁻¹ + ((z-X 0)⁻¹-(z-c)⁻¹) + D n * (z⁻¹-(z-X n)⁻¹) := by
  have e := (Finset.sum_range_succ (fun i ↦ D i/(z-X i)) n).symm.trans
    (Finset.sum_range_succ' (fun i ↦ D i/(z-X i)) n)
  rw [s.start] at e
  rw [pushed,Finset.sum_sub_distrib,← Finset.sum_div,signed,Finset.sum_range_succ',s.start,poles]
  simp only [div_eq_mul_inv] at *
  linear_combination e

end Orbit

end
end MandelbrotArea.Periods.Pushforward
