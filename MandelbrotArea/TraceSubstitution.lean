module

public import MandelbrotArea.ScaledTrace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Reading a parameter residue in an analytic coordinate
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


/-- A residue with a test function as multiplier. -/
@[expose] public def tested (n : ℕ) (a : ℂ) (f : ℂ → ℂ) :=
  coeff (fun u ↦ numerator (n+1) a u * f (a+u)) n

/-- A change of variable just for the residue, including the derivative
    of the coordinate. The displayed right-hand side is regular at 0. -/
public theorem substitute_test {T : ℂ → ℂ} (t₀ : AnalyticAt ℂ T a)
    (s : AnalyticAt ℂ g 0) (u : deriv g 0 ≠ 0)
    (e : g 0 = a) (t : AnalyticAt ℂ h 0)
    (l : ∀ᶠ w in 𝓝[≠] (0:ℂ), w^(i+1) * trace (i+1) (g w) = h w) :
    tested i a T = coeff (fun z ↦ h z * (T (g z) * deriv g z)) i := by
  let J := dslope g 0
  have p : AnalyticAt ℂ J 0 := s.dslope
  have d : J 0 ≠ 0 := by unfold J; rwa [dslope_same]
  have m : (fun z ↦ z*J z) = fun z ↦ g z - a := by
    funext z
    simpa only [sub_zero,smul_eq_mul,e] using sub_smul_dslope g 0 z
  have v : AnalyticAt ℂ (fun z ↦ z*J z) 0 := analyticAt_id.fun_mul p
  have A : AnalyticAt ℂ (fun t ↦ numerator (i+1) a t * T (a+t)) 0 :=
    (numerator_analytic _ a).fun_mul
      (t₀.comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero a))
  have L : AnalyticAt ℂ (fun z ↦ T (g z) * deriv g z) 0 :=
    (t₀.comp_of_eq s e).fun_mul s.deriv
  have y := A.comp_of_eq v (zero_mul _)
  have b := y.fun_mul (v.deriv.fun_mul ((p.fun_inv d).fun_pow (i+1)))
  rw [tested,← Reversion.change p d A]
  apply coeff_congr
  apply (b.frequently_eq_iff_eventually_eq (t.fun_mul L)).mp
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,l,
    (p.continuousAt.eventually_ne d).filter_mono nhdsWithin_le_nhds] with z nz k j
  have x : z ≠ 0 := nz
  have f : a + z * J z = g z := by rw [congrFun m z]; ring
  rw [comp_apply,numerator_off _ _ (mul_ne_zero x j),f,mul_pow,m,deriv_sub_const,← k,inv_pow]
  field_simp

public theorem regular_test {T : ℂ → ℂ} (t₀ : AnalyticAt ℂ T a)
    (s : AnalyticAt ℂ g 0) (u : deriv g 0 ≠ 0)
    (e : g 0 = a) (t : Removable fun z ↦ trace (i+1) (g z)) :
    tested i a T = 0 := by
  obtain ⟨h,v,l⟩ := t
  have d : AnalyticAt ℂ (fun z ↦ T (g z) * deriv g z) 0 :=
    (t₀.comp_of_eq s e).fun_mul s.deriv
  have a₀ : AnalyticAt ℂ (fun z : ℂ ↦ z^(i+1) * h z) 0 :=
    (analyticAt_id.fun_pow _).fun_mul v
  have b := substitute_test (i:=i) t₀ s u e a₀ (by filter_upwards [l] with z y using congrArg _ y)
  rw [b]
  simp only [mul_assoc]
  rw [coeff_shift (v.fun_mul d),ite_eq_right (by omega)]

public theorem singular_test {T : ℂ → ℂ} (t₀ : AnalyticAt ℂ T a)
    (s : AnalyticAt ℂ g 0) (u : deriv g 0 ≠ 0)
    (e : g 0 = a) (c : ℂ) (d : k ≤ i)
    (t : Removable fun z ↦ trace (i+1) (g z) - c / z^(k+1)) :
    tested i a T = c * coeff (fun z ↦ T (g z) * deriv g z) k := by
  have P : AnalyticAt ℂ (fun z ↦ T (g z) * deriv g z) 0 :=
    (t₀.comp_of_eq s e).fun_mul s.deriv
  obtain ⟨h,v,l⟩ := t
  have b := substitute_test (i:=i) t₀ s u e (h:=fun z ↦ z^(i-k)*c + z^(i+1)*h z)
    (((analyticAt_id.fun_pow _).fun_mul analyticAt_const).fun_add
      ((analyticAt_id.fun_pow _).fun_mul v)) (by
    filter_upwards [l,self_mem_nhdsWithin] with z a₀ x
    have w : z ≠ 0 := x
    rw [← a₀,show z^(i+1) = z^(i-k)*z^(k+1) by rw [← pow_add]; congr 1; omega]
    field_simp
    ring)
  rw [b]
  conv_lhs => simp only [add_mul,mul_assoc]
  rw [coeff_add (f:=fun z ↦ z^(i-k) * (c * (T (g z) * deriv g z))) (g:=fun z ↦ z^(i+1) * (h z * (T (g z) * deriv g z)))
    ((analyticAt_id.fun_pow _).fun_mul (analyticAt_const.fun_mul P))
    ((analyticAt_id.fun_pow _).fun_mul (v.fun_mul P)),
    coeff_shift (v.fun_mul P),ite_eq_right (by omega),add_zero,
    coeff_shift (analyticAt_const.fun_mul P),ite_eq_left (Nat.sub_le _ _),
    Nat.sub_sub_self d,Reversion.scale P]

public theorem regular_residue (s : AnalyticAt ℂ g 0) (u : deriv g 0 ≠ 0)
    (e : g 0 = a) (t : Removable fun z ↦ trace i (g z)) :
    residue i a = 0 := by
  cases i with
  | zero => simp [residue]
  | succ i =>
    simpa [tested,residue] using regular_test (T:=fun _ ↦ 1) analyticAt_const s u e t

public theorem singular_residue (s : AnalyticAt ℂ g 0) (u : deriv g 0 ≠ 0)
    (e : g 0 = a) (c : ℂ) (d : k ≤ i)
    (t : Removable fun z ↦ trace (i+1) (g z) - c / z^(k+1)) :
    residue (i+1) a = c * ((k+1:ℂ)*coeff g (k+1)) := by
  simpa [tested,residue,Reversion.diff] using
    singular_test (T:=fun _ ↦ 1) analyticAt_const s u e c d t

end
end MandelbrotArea.Periods.Susceptibility
