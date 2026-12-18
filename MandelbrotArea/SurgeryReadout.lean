module

public import MandelbrotArea.SurgeryObserve
public import MandelbrotArea.Jets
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
# A short recurrence computing the detector exactly
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

open Renorm.Visits

namespace Detector

/-- Formal division of a derivative row by the original row. -/
@[expose] public def quotientRow (D : ℕ → ℂ) (m : ℕ) : ℂ :=
  (((m:ℂ)+1) * D (m+1) -
    ∑ i ∈ Finset.range m, if _ : i < m then quotientRow D i * D (m-i) else 0) / D 0
termination_by m

public theorem quotientRow_correct (a : AnalyticAt ℂ f 0) (u : f 0 ≠ 0) (m : ℕ) :
    quotientRow (coeff f) m = logarithmic f m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let g := fun z ↦ deriv f z / f z
    have v : AnalyticAt ℂ g 0 := a.deriv.fun_div a u
    have l : (fun z ↦ g z*f z) =ᶠ[𝓝 0] deriv f := by
      filter_upwards [a.continuousAt.eventually_ne u] with z q using div_mul_cancel₀ _ q
    have b := coeff_congr l m
    rw [coeff_mul v a,Finset.sum_range_succ,Nat.sub_self,
      Reversion.zero,Reversion.diff,add_comm] at b
    rw [quotientRow,Reversion.zero,div_eq_iff u]
    have w : ∀ i ∈ Finset.range m,
        (if _ : i < m then quotientRow (coeff f) i * coeff f (m-i) else 0) =
          coeff g i * coeff f (m-i) := by
      intro i k
      rw [dite_eq_left (Finset.mem_range.mp k),ih i (Finset.mem_range.mp k)]
      rfl
    rw [Finset.sum_congr rfl w]
    exact (eq_sub_iff_add_eq.mpr b).symm

public theorem quotientRow_prefix {D E : ℕ → ℂ} (e : ∀ i ≤ m+1, D i = E i) :
    quotientRow D m = quotientRow E m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    conv_lhs => rw [quotientRow]
    conv_rhs => rw [quotientRow]
    rw [e _ le_rfl,e _ (Nat.zero_le _)]
    congr 2
    refine Finset.sum_congr rfl ?_
    intro i z
    have q := Finset.mem_range.mp z
    rw [dite_eq_left q,dite_eq_left q,ih i q (fun j l ↦ e _ (by omega)),e (m-i) (by omega)]

@[expose] public def derivatives (V : ℕ → ℂ) (n j : ℕ) :=
  (Jet.step (fun i ↦ (V i,V i)) n j).2

@[expose] public def test (n b : ℕ) (V : ℕ → ℂ) :=
  ∃ j < 10*depth n b, 2*(depth n b:ℝ)*(j+1)*8^(j+1) <
    ‖quotientRow (derivatives V n) j‖

public lemma derivatives_correct (a : AnalyticAt ℂ f 0) (n : ℕ) :
    derivatives (coeff f) n = coeff (fun z ↦ dyn (f z) n) := by
  ext j : 1
  exact congrArg Prod.snd (Jet.step_correct a a n j)

public theorem test_correct (a : AnalyticAt ℂ f 0) (h : f 0 ∉ attracting) (n b : ℕ) :
    test n b (coeff f) ↔ observe n b f := by
  have p : AnalyticAt ℂ (fun z ↦ dyn (f z) n) 0 := (dyn_analytic _ _).comp a
  have q : dyn (f 0) n ≠ 0 := (no_short_of_out h n).nonzero
  simp only [test,observe,signal,derivatives_correct a,quotientRow_correct p q]

/-- Agreement through the tested order suffices for all arithmetic. -/
public theorem test_prefix {V W : ℕ → ℂ} {b : ℕ}
    (h : ∀ i ≤ 10*depth n b, V i = W i) : test n b V ↔ test n b W := by
  have v (j) (m : j < 10*depth n b) :
      quotientRow (derivatives V n) j = quotientRow (derivatives W n) j := by
    apply quotientRow_prefix
    intro k y
    have e : ∀ i < 10*depth n b+1, (V i,V i) = (W i,W i) :=
      fun i z ↦ by rw [h i (by omega)]
    exact congrArg Prod.snd (Jet.step_prefix e n k (by omega))
  exact exists_congr fun j ↦ and_congr_right fun m ↦ by rw [v j m]

end Detector

end
end MandelbrotArea.Periods.Surgery
