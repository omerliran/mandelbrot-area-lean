module

public import MandelbrotArea.Reversion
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
# Holomorphic factors at zero and removability on a punctured neighborhood
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


@[expose] public def Vanishes (k : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ h, AnalyticAt ℂ h 0 ∧ ∀ᶠ w in 𝓝 0, f w = w^k * h w

@[expose] public def HasOrder (k : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ h, AnalyticAt ℂ h 0 ∧ h 0 ≠ 0 ∧ ∀ᶠ w in 𝓝 0, f w = w^k * h w

@[expose] public def Removable (f : ℂ → ℂ) : Prop :=
  ∃ h, AnalyticAt ℂ h 0 ∧ f =ᶠ[𝓝[≠] 0] h

public lemma first_factor (b : AnalyticAt ℂ f 0) (e : f 0 = 0) : Vanishes 1 f := by
  refine ⟨dslope f 0,b.dslope,Eventually.of_forall fun w ↦ ?_⟩
  simpa only [sub_zero,smul_eq_mul,e,pow_one] using (sub_smul_dslope f 0 w).symm

public lemma at_origin (b : AnalyticAt ℂ f 0) (e : f 0 ≠ 0) : HasOrder 0 f :=
  ⟨f,b,e,Eventually.of_forall fun _ ↦ by simp⟩

public lemma Vanishes.of_eventuallyEq (b : Vanishes k f) (e : g =ᶠ[𝓝 0] f) : Vanishes k g := by
  obtain ⟨h,a,t⟩ := b
  exact ⟨h,a,e.trans t⟩

public lemma Vanishes.mul (b : Vanishes k f) (d : Vanishes l g) :
    Vanishes (k+l) fun z ↦ f z * g z := by
  obtain ⟨h,a,t⟩ := b
  obtain ⟨j,p,u⟩ := d
  refine ⟨_,a.fun_mul p,?_⟩
  filter_upwards [t,u] with w x y
  rw [x,y,pow_add]
  ring

public lemma Vanishes.times (b : Vanishes k f) (d : AnalyticAt ℂ g 0) :
    Vanishes k fun z ↦ f z * g z := by
  obtain ⟨h,a,t⟩ := b
  refine ⟨_,a.fun_mul d,?_⟩
  filter_upwards [t] with w x
  rw [x,mul_assoc]

public lemma Vanishes.add (b : Vanishes k f) (d : Vanishes k g) :
    Vanishes k fun z ↦ f z + g z := by
  obtain ⟨h,a,t⟩ := b
  obtain ⟨j,p,u⟩ := d
  refine ⟨_,a.fun_add p,?_⟩
  filter_upwards [t,u] with w x y
  rw [x,y,mul_add]

public lemma Vanishes.unit (b : Vanishes (k+2) (fun z ↦ f z-z)) : HasOrder 1 f := by
  obtain ⟨h,a,t⟩ := b
  refine ⟨fun w ↦ 1 + w^(k+1) * h w,
    analyticAt_const.fun_add ((analyticAt_id.fun_pow _).fun_mul a),by simp,?_⟩
  filter_upwards [t] with w x
  rw [pow_succ _ (k+1)] at x
  linear_combination x

public lemma HasOrder.mul (b : HasOrder k f) (d : HasOrder l g) :
    HasOrder (k+l) fun z ↦ f z * g z := by
  obtain ⟨h,a,e,t⟩ := b
  obtain ⟨j,p,s,u⟩ := d
  refine ⟨_,a.fun_mul p,mul_ne_zero e s,?_⟩
  filter_upwards [t,u] with w x y
  rw [x,y,pow_add]
  ring

public lemma HasOrder.of_eventuallyEq (b : HasOrder k f) (e : g =ᶠ[𝓝 0] f) : HasOrder k g := by
  obtain ⟨h,a,s,t⟩ := b
  exact ⟨h,a,s,e.trans t⟩

public lemma regular (b : AnalyticAt ℂ f 0) : Removable f := ⟨_,b,EventuallyEq.rfl⟩

public lemma Removable.congr (b : Removable f) (e : g =ᶠ[𝓝[≠] 0] f) : Removable g := by
  obtain ⟨h,a,t⟩ := b
  exact ⟨h,a,e.trans t⟩

public lemma Removable.add (b : Removable f) (d : Removable g) :
    Removable fun z ↦ f z + g z := by
  obtain ⟨h,a,t⟩ := b
  obtain ⟨j,p,u⟩ := d
  exact ⟨_,a.fun_add p,t.add u⟩

public lemma Removable.sub (b : Removable f) (d : Removable g) :
    Removable fun z ↦ f z - g z := by
  obtain ⟨h,a,t⟩ := b
  obtain ⟨j,p,u⟩ := d
  exact ⟨_,a.fun_sub p,t.sub u⟩

public lemma Removable.mul (b : Removable f) (d : Removable g) :
    Removable fun z ↦ f z * g z := by
  obtain ⟨h,a,t⟩ := b
  obtain ⟨j,p,u⟩ := d
  exact ⟨_,a.fun_mul p,t.mul u⟩

public lemma removable_sum {ι : Type} (s : Finset ι) (F : ι → ℂ → ℂ)
    (b : ∀ i ∈ s, Removable (F i)) : Removable fun z ↦ ∑ i ∈ s, F i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regular (analyticAt_const (v:=(0:ℂ)))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (b _ (Finset.mem_insert_self i s)).add (ih fun j m ↦ b j (Finset.mem_insert_of_mem m))

public lemma HasOrder.invert (b : HasOrder 0 f) : Removable fun z ↦ (f z)⁻¹ := by
  obtain ⟨h,a,e,t⟩ := b
  refine ⟨_,a.fun_inv e,?_⟩
  filter_upwards [t.filter_mono nhdsWithin_le_nhds] with w u
  simp [u]

/-- Cancelling the pole of a block of inverse derivatives. -/
public lemma inverse_step (u : HasOrder k f) (b : Vanishes (k+2) (fun z ↦ g z-z)) :
    Removable fun z ↦ (f z * g z)⁻¹ - (f z)⁻¹ / z := by
  obtain ⟨j,p,v,m⟩ := b.unit
  obtain ⟨h,a,e,t⟩ := u
  obtain ⟨l,d,r⟩ := b
  refine ⟨fun z ↦ -l z/(h z * j z),d.fun_neg.fun_div (a.fun_mul p) (mul_ne_zero e v),?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (t.and (m.and (r.and ((a.continuousAt.eventually_ne e).and
      (p.continuousAt.eventually_ne v))))).filter_mono nhdsWithin_le_nhds] with z y u
  obtain ⟨s,f₀,q,H,J⟩ := u
  have nz : z ≠ 0 := y
  simp only [pow_one] at f₀
  rw [f₀,pow_add,pow_two] at q
  rw [s,f₀]
  field_simp
  apply mul_left_cancel₀ nz
  linear_combination -q

end
end MandelbrotArea.Periods.Susceptibility
