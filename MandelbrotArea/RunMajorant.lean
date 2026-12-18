module

public import MandelbrotArea.RealExpansion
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
import Ray.Multibrot.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An exponential bound on inverse derivatives through a long return

The telescoping estimate at multiples controls the entire prefix.
For a fixed starting period the same summable sequence works for
all lengths and parameters.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Kneading
noncomputable section


open RealBounds
variable {a c x y z : ℝ} {q i j n k m : ℕ}

variable {B T b : ℝ}

public lemma fill (r : Row x q) (s : FullRun x q m)
    (g : Expansion q (clearance q) B T) (l : i < q*(m+2)) :
    3/86 * B^(i/q) ≤ Real.exp (T*6) * (4^q*‖dyn x i‖) := by
  have p := r.pos
  have k : i/q ≤ m+1 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul p).mpr (by rwa [Nat.mul_comm]))
  have a : i < q*(i/q+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  have z : q*(i/q+1) ≤ i+q := by
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (show i ≤ q*(i/q+1)-1 by omega)
  have bound : ‖dyn x (q*(i/q+1)-1)‖ ≤ 4^q*‖dyn x i‖ := by
    rw [e,add_comm]
    exact (dyn_bound r.infinite.infinite.exceptional_mem.1 i u).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
        (by omega : u ≤ q)) (norm_nonneg _))
  exact (blocks r s g k).trans (mul_le_mul (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (toll_bound _ _ _) g.cost.le)) bound (norm_nonneg _)
    (Real.exp_pos _).le)

public lemma smaller (h : 1 < B) (q : ℕ) : ∃ b : ℝ, 1 < b ∧ b^q < B := by
  have a : Tendsto (fun t : ℝ ↦ t^q) (𝓝[>] 1) (𝓝 1) := by
    simpa only [one_pow] using (show Tendsto (fun t : ℝ ↦ t^q) (𝓝[>] 1) (𝓝 ((1:ℝ)^q)) from
      (continuous_id.pow q).continuousAt.continuousWithinAt)
  exact ((show ∀ᶠ b : ℝ in 𝓝[>] 1, 1 < b from self_mem_nhdsWithin).and
    (a.eventually_lt_const h)).exists

public theorem exponential (p : 0 < q) :
    ∃ b C : ℝ, 1 < b ∧ 0 < C ∧ ∀ x m i, Row x q → FullRun x q m → i < q*(m+2) →
      b^i ≤ C * ‖dyn x i‖ := by
  obtain ⟨B,T,g⟩ := expansion p (clearance_pos q)
  obtain ⟨b,u,v⟩ := smaller g.factor q
  have d := zero_lt_one.trans g.factor
  refine ⟨b,B*(Real.exp (T*6)*4^q)/(3/86),u,by positivity,fun x m i r s l ↦ ?_⟩
  have a : i < q*(i/q+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  have k : b^i ≤ B^(i/q+1) := (pow_le_pow_right₀ u.le a.le).trans (by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) v.le (i/q+1))
  rw [pow_succ'] at k
  refine k.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ) < 3/86)]
  convert mul_le_mul_of_nonneg_left (fill r s g l) d.le using 1 <;> ring

public theorem majorant (p : 0 < q) :
    ∃ A : ℕ → ℝ, Summable A ∧ (∀ i, 0 ≤ A i) ∧
      ∀ x m i, Row x q → FullRun x q m → i < q*(m+2) → ‖(dyn x i)⁻¹‖ ≤ A i := by
  obtain ⟨b,C,u,v,w⟩ := exponential p
  have a := zero_lt_one.trans u
  refine ⟨fun i ↦ C*(b⁻¹)^i,
    (summable_geometric_of_lt_one (inv_nonneg.mpr a.le) (inv_lt_one_of_one_lt₀ u)).mul_left _,
    fun _ ↦ by positivity,fun x m i r s l ↦ ?_⟩
  have t := w x m i r s l
  have d : 0 < ‖dyn x i‖ := pos_of_mul_pos_right ((pow_pos a i).trans_le t) v.le
  dsimp only
  rw [norm_inv,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm,← div_eq_mul_inv,
    div_le_iff₀ d]
  exact t

end
end MandelbrotArea.Periods.Renorm.Kneading
