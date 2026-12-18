module

public import MandelbrotArea.TreeInverseCircuit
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
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Values of the regularized coefficients at the superattracting parameter
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

/-- The analytic extension of a punctured germ with prescribed value. -/
@[expose] public def Fills (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ h, AnalyticAt ℂ h 0 ∧ h 0 = z ∧ f =ᶠ[𝓝[≠] 0] h

public lemma fills (s : AnalyticAt ℂ f 0) : Fills f (f 0) := ⟨f,s,rfl,EventuallyEq.rfl⟩

public lemma filled_const (z : ℂ) : Fills (fun _ ↦ z) z := fills analyticAt_const

namespace Fills

public lemma congr (s : Fills f a) (e : g =ᶠ[𝓝[≠] 0] f) : Fills g a := by
  obtain ⟨h,t,b,m⟩ := s
  exact ⟨h,t,b,e.trans m⟩

public lemma sub (s : Fills f a) (t : Fills g c) : Fills (fun z ↦ f z - g z) (a-c) := by
  obtain ⟨h,t',rfl,m⟩ := s
  obtain ⟨j,u,rfl,l⟩ := t
  exact ⟨_,t'.fun_sub u,rfl,m.sub l⟩

public lemma add (s : Fills f a) (t : Fills g c) : Fills (fun z ↦ f z + g z) (a+c) := by
  obtain ⟨h,t',rfl,m⟩ := s
  obtain ⟨j,u,rfl,l⟩ := t
  exact ⟨_,t'.fun_add u,rfl,m.add l⟩

public lemma mul (s : Fills f a) (t : Fills g c) : Fills (fun z ↦ f z * g z) (a*c) := by
  obtain ⟨h,t',rfl,m⟩ := s
  obtain ⟨j,u,rfl,l⟩ := t
  exact ⟨_,t'.fun_mul u,rfl,m.mul l⟩

public lemma sum {ι : Type} (S : Finset ι) {u : ι → ℂ → ℂ} {v : ι → ℂ}
    (s : ∀ i ∈ S, Fills (u i) (v i)) : Fills (fun z ↦ ∑ i ∈ S, u i z) (∑ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using filled_const 0
  | @insert i S e ih =>
    simp only [Finset.sum_insert e]
    exact (s i (Finset.mem_insert_self i S)).add (ih fun j m ↦ s _ (Finset.mem_insert_of_mem m))

end Fills

variable (b : Branch a n 1) (s : ∀ j < n, critical j a ≠ 0)
include s

public lemma punctured_dyn (i : ℕ) : ∀ᶠ w in 𝓝[≠] (0:ℂ), dyn (b.g w) i ≠ 0 := by
  have m : i%(n+1) ≤ n := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have e := order b s (i/(n+1)) m
  rw [Nat.div_add_mod] at e
  obtain ⟨j,u,t,d⟩ := e
  filter_upwards [self_mem_nhdsWithin,
    (d.and (u.continuousAt.eventually_ne t)).filter_mono nhdsWithin_le_nhds] with w y r
  rw [r.1]
  exact mul_ne_zero (pow_ne_zero _ (show w ≠ 0 from y)) r.2

public lemma finite_value (i : ℕ) :
    Fills (fun w ↦ reciprocal (b.g w) (i+(n+1)) - reciprocal (b.g w) i / w)
      (reciprocal a (i%(n+1)) / 2) := by
  obtain ⟨L,H,r,m⟩ := circuit_change b s i
  let T := fun w ↦ 1 + dyn (b.g w) i * w * L w
  have ag := b.analytic 0 (mem_ball_self b.pos)
  have v : AnalyticAt ℂ T 0 := analyticAt_const.fun_add
    ((((along ag ag i).2).fun_mul analyticAt_id).fun_mul H)
  have e : T 0 ≠ 0 := by simp [T]
  refine ⟨_,H.fun_neg.fun_div v e,by simp [T,r,reciprocal],?_⟩
  filter_upwards [self_mem_nhdsWithin,punctured_dyn b s i,
    (m.and (v.continuousAt.eventually_ne e)).filter_mono nhdsWithin_le_nhds] with w o d t
  have p : w ≠ 0 := o
  have q := t.2
  have k : block b i w = w*T w := by rw [t.1]; unfold T; ring
  rw [reciprocal,reciprocal,block_eq,k]
  field_simp
  unfold T
  ring

end
end MandelbrotArea.Periods.Susceptibility
