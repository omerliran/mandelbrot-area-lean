module

public import MandelbrotArea.Jets
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Orbit arithmetic for the complete radial sum

Given a center a and its first return time n+1, the inverse coefficients
are computed by finite field operations. No derivatives of an unknown
analytic function and no integrals occur in the recursion.
-/

open Filter Finset Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Jet
@[expose] public noncomputable section

def sensitivity (a : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => 2*critical n a*sensitivity a n+1

lemma sensitivity_eq (a : ℂ) (n : ℕ) : sensitivity a n = deriv (critical n) a := by
  induction n with
  | zero => simp [sensitivity,critical]
  | succ n ih => rw [sensitivity,param_succ,ih]

/-- At order k+1 first solve the multiplier equation, then the periodic
point equation. The row supplied to this operation is zero above k. -/
def solve (a : ℂ) (n k : ℕ) (x : Row) : ℂ × ℂ :=
  let v := step x (n+1) (k+1)
  let m := ((if k+1 = 1 then 1 else 0) - v.2) / (2*dyn a n)
  ((m-v.1)/sensitivity a n,m)

def build (a : ℂ) (n : ℕ) : ℕ → Row
  | 0 => fun i ↦ if i = 0 then (a,0) else 0
  | k+1 => fun i ↦
    let x := build a n k
    if i = k+1 then solve a n k x else x i

lemma solved {a : ℂ} {n : ℕ} (b : Branch a n 1) (h : critical n a = 0)
    (first : ∀ i < n, critical i a ≠ 0) {k : ℕ} {x : Row}
    (agree : ∀ i < k+1, input b.g b.p i = x i) (empty : x (k+1) = 0) :
    solve a n k x = input b.g b.p (k+1) := by
  have z : input b.g b.p 0 = (a,0) := by simp [input,coeff,b.center,b.marked]
  obtain ⟨l,r⟩ := step_delta z agree empty n
  rw [step_equation b] at l r
  dsimp only at l r
  have d := mul_ne_zero two_ne_zero (dyn_before_return first)
  have t : ((if k+1 = 1 then (1:ℂ) else 0)-(step x (n+1) (k+1)).2)/(2*dyn a n)
      = (input b.g b.p (k+1)).2 := by
    rw [div_eq_iff d,r]
    ring
  unfold solve
  dsimp only
  rw [t,sensitivity_eq]
  refine Prod.ext ?_ rfl
  dsimp only
  rw [div_eq_iff (center_simple h),l]
  ring

theorem build_spec {a : ℂ} {n : ℕ} (b : Branch a n 1) (h : critical n a = 0)
    (first : ∀ i < n, critical i a ≠ 0) (k i : ℕ) :
    build a n k i = if i ≤ k then input b.g b.p i else 0 := by
  induction k generalizing i with
  | zero =>
    cases i <;> simp [build,input,coeff,b.center,b.marked]
  | succ k ih =>
    have l : ∀ j < k+1, input b.g b.p j = build a n k j := by
      intro j hj
      rw [ih,ite_eq_left (by omega)]
    have e : build a n k (k+1) = 0 := by simp [ih]
    by_cases en : i = k+1
    · subst i
      simp only [build,ite_true,le_refl,solved b h first l e]
    · simp only [build,ite_eq_right en,ih,show i ≤ k+1 ↔ i ≤ k by omega]

def value (a : ℂ) (n k : ℕ) := (build a n k k).1

theorem value_eq (a : ↑centers) (k : ℕ) : value a (index a) k = coefficient a k := by
  rw [value,build_spec (inverseBranch a) (index_spec a).1 (index_spec a).2,
    ite_eq_left le_rfl]
  rfl

def term (a : ↑centers) (k : ℕ) := π*k*‖value a (index a) k‖^2

theorem term_eq (a : ↑centers) (k : ℕ) : term a k = centerTerm a k := by
  rw [term,value_eq,centerTerm]

theorem all_terms : HasSum (Function.uncurry term) (MeasureTheory.volume.real attracting) :=
  center_series.congr_fun fun ⟨a,k⟩ ↦ term_eq a k

theorem radial_total :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * ((∑' x : ↑centers × ℕ, term x.1 x.2 : ℝ) : ℂ) := by
  simp only [term_eq,radial_center_series]

end
end MandelbrotArea.Periods.Jet
