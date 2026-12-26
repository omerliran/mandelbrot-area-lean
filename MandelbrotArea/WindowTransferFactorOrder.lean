module

public import MandelbrotArea.WindowTransferFactor
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Local orders and multiplicities of window roots
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

private lemma eval_analytic (P : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (fun x ↦ P.eval x) z :=
  AnalyticOnNhd.eval_polynomial P z (mem_univ _)

private lemma eval_order {P : ℂ[X]} (p : P ≠ 0) (z : ℂ) :
    analyticOrderAt (fun x ↦ P.eval x) z = P.rootMultiplicity z := by
  obtain ⟨R,e,u⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p z
  apply (eval_analytic P z).analyticOrderAt_eq_natCast.mpr
  refine ⟨fun x ↦ R.eval x,eval_analytic R z,fun h ↦ u (dvd_iff_isRoot.mpr h),?_⟩
  exact Eventually.of_forall fun x ↦ by
    simpa only [eval_mul,eval_pow,eval_sub,eval_X,eval_C,smul_eq_mul] using
      congrArg (Polynomial.eval x) e

/-- Local multiplication by a nonvanishing factor preserves root counts,
and the power multiplies each root's multiplicity. -/
public theorem inside_order {D : Set ℂ} {P Q : ℂ[X]} {k : ℕ}
    (p : P ≠ 0) (q : Q ≠ 0)
    (u : ∀ z ∈ D, ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧ f z ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, P.eval y = (Q.eval y)^k * f y) :
    (inside D P).card = k * (inside D Q).card := by
  have eq : inside D P = k • inside D Q := by
    apply Multiset.ext.mpr
    intro z
    rw [Multiset.count_nsmul,inside,inside,Multiset.count_filter,Multiset.count_filter]
    by_cases hz : z ∈ D
    · rw [ite_eq_left hz,ite_eq_left hz,count_roots,count_roots]
      obtain ⟨f,a,n,e⟩ := u z hz
      have t : (fun y ↦ P.eval y) =ᶠ[𝓝 z] ((fun y ↦ Q.eval y) ^ k) * f := e
      apply ENat.natCast_inj.mp
      rw [← eval_order p z,analyticOrderAt_congr t,analyticOrderAt_mul
        ((eval_analytic Q z).pow k) a,a.analyticOrderAt_eq_zero.mpr n,add_zero,
        analyticOrderAt_pow (eval_analytic Q z),eval_order q z,nsmul_eq_mul,Nat.cast_mul]
    · rw [ite_eq_right hz,ite_eq_right hz,mul_zero]
  rw [eq,Multiset.card_nsmul]

public theorem inside_unique {D : Set ℂ} {P : ℂ[X]} (p : P ≠ 0)
    (u : ∀ x ∈ D, ∀ y ∈ D, P.eval x = 0 → P.eval y = 0 → x = y)
    (s : ∀ x ∈ D, P.eval x = 0 → deriv (fun z ↦ P.eval z) x ≠ 0) :
    (inside D P).card ≤ 1 := by
  by_cases h : inside D P = 0
  · simp [h]
  obtain ⟨x,m⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨hx,e⟩ := (inside_mem p).mp m
  have c : (inside D P).count x = (inside D P).card := by
    apply Multiset.count_eq_card.mpr
    intro y hy
    obtain ⟨d,t⟩ := (inside_mem p).mp hy
    exact u x hx y d e t
  rw [← c,inside,Multiset.count_filter,ite_eq_left hx,count_roots]
  apply le_of_eq
  apply ENat.natCast_inj.mp
  rw [← eval_order p x,Nat.cast_one]
  exact (eval_analytic P x).analyticOrderAt_eq_one_of_zero_deriv_ne_zero e (s x hx e)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
