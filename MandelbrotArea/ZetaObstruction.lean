module

public import MandelbrotArea.SignedDerivatives
public import MandelbrotArea.SlowIncrements
public import MandelbrotArea.DyadicCounts
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact abscissa of both area formulas

Both Dirichlet series for the inner value have unbounded first
derivative at the right endpoint. For both series of the exterior
formula we prove the corresponding assertion at derivative order five.
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.PositiveZeta
noncomputable section

open PolynomialGrid ArithmeticTerm

namespace Form

variable {d : ℕ → ℕ} (b : Form) (D : Data d)


public lemma unit_pos : 0 < b.unitCost := by unfold unitCost; positivity

public lemma site_log (n : ℕ) : (n:ℝ) ≤ Real.log (b.site n) := by
  have l : (1:ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have c : (1:ℝ) ≤ b.unitCost := by exact_mod_cast b.unit_pos
  rw [site_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_mul (by positivity) (by linarith),Real.log_pow,Nat.cast_add,Nat.cast_one]
  nlinarith [Real.log_nonneg c]

public lemma moment_bound (k n : ℕ) :
    momentCost d k n ≤ b.unitCost * cost (b.repPoly D) k 1 (b.site n) := by
  rw [momentCost,jump,cost_unit,site_fiber]
  have m : (0:ℝ) < b.unitCost := by exact_mod_cast b.unit_pos
  have y : (b.site n:ℝ) = 4^(n+1)*b.unitCost := by exact_mod_cast b.site_eq n
  calc
    _ ≤ Real.log (b.site n)^k * (d n / 4^(n+1):ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (b.site_log n) _) (by positivity)
    _ = _ := by rw [y]; field_simp

public lemma divergence {k : ℕ} (a : ¬Summable (momentCost d k)) :
    ¬ Summable (cost (b.repPoly D) k 1) := by
  intro e
  apply a
  refine ((e.comp_injective b.inj).mul_left (b.unitCost:ℝ)).of_nonneg_of_le
    (fun n ↦ by unfold momentCost jump; positivity) (b.moment_bound D _)

end Form

open Circuit (inside outside)
open LSeries

@[expose] public def Exact (q : MvPolynomial ι ℤ) (k : ℕ) :=
  Admissible q ∧
  abscissaOfAbsConv (reps q) = 1 ∧
  (∀ s : ℂ, Summable (fun x ↦ power q x s) ↔ 1 ≤ s.re) ∧
  Tendsto (fun x : ℝ ↦ ((-1:ℂ)^k * iteratedDeriv k (Z q) (x:ℂ)).re)
    (𝓝[>] 1) atTop ∧
  ∀ G : ℂ → ℂ, G =ᶠ[𝓝[{s : ℂ | 1 < s.re}] 1] Z q → ¬AnalyticAt ℂ G 1

public theorem exact_boundary {d : ℕ → ℕ} (b : Form) (D : Data d) {k : ℕ}
    (h : Summable (jump d)) (a : ¬Summable (momentCost d k)) :
    Exact (b.repPoly D) k := by
  have p : Admissible (b.repPoly D) := b.valid (weighted D.spec h.hasSum).summable
  have u := b.divergence D a
  have l := p.abscissa u
  refine ⟨p,l,fun s ↦ ⟨fun t ↦ ?_,p.summable⟩,p.blowup u,fun _ ↦ p.singular u⟩
  have e := ((p.summable_iff s).mp t).abscissaOfAbsConv_le
  rw [l] at e
  exact_mod_cast e

public theorem exact_abscissas :
    Exact (A inside) 1 ∧ Exact (B inside) 1 ∧ Exact (A outside) 5 ∧ Exact (B outside) 5 :=
  ⟨exact_boundary .straight inside inside_sum.summable inside_slow,
    exact_boundary .shifted inside inside_sum.summable inside_slow,
    exact_boundary .straight outside outside_sum.summable outside_slow,
    exact_boundary .shifted outside outside_sum.summable outside_slow⟩

end
end MandelbrotArea.PositiveZeta
