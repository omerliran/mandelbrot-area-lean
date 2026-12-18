module

public import MandelbrotArea.ExpansionBlocks
public import MandelbrotArea.ClearCoverage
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Complex coverage near an expanding postcritical set

For each fixed separation scale, earlier visits in the outer annulus
supply a geometric majorant. The constants work throughout a
neighborhood, before taking any return period to infinity.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Expansion
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}

open SummableOrbit

public lemma Active.dominated (h : Active c P) (a : 0 < R) :
    ∃ A : ℕ → ℝ, Summable A ∧ (∀ i, 0 ≤ A i) ∧
      ∀ᶠ z in 𝓝 c, z ∈ M → ∀ n, (∀ i < n, 5*R ≤ ‖critical i z‖) → Dominated A z (n+1) := by
  obtain ⟨b,A,v,u,w⟩ := h.exp (show 0 < 5*R by positivity)
  have e := one_pos.trans v
  refine ⟨fun i ↦ A⁻¹ * (b⁻¹)^i, (summable_geometric_of_lt_one (inv_nonneg.mpr e.le)
    (inv_lt_one_of_one_lt₀ v)).mul_left _,fun i ↦ by positivity,?_⟩
  filter_upwards [w] with z t k n p i hi
  have g : Stays z z (5*R) i := by
    intro j l
    rw [point,← critical_eq]
    exact ⟨p j (by omega),critical_bound k j⟩
  have d : A*b^i ≤ ‖dyn z i‖ := t z i g
  dsimp only
  rw [norm_inv,inv_pow,← mul_inv]
  exact inv_anti₀ (by positivity) d

@[expose] public def Close (z : ℂ) (n : ℕ) :=
  ∃ C : ↑components, period C = n+1 ∧ score z C ≤ 4608^2

public theorem Active.cover (h : Active c P) (a : 0 < R) :
    ∃ N, ∀ᶠ z in 𝓝 c, z ∈ exceptional → ∀ n ≥ N, ∀ K, Clear.Core z n R K → Close z n := by
  obtain ⟨A,s,p,w⟩ := h.dominated a
  obtain ⟨N,v⟩ := Clear.family s p a
  refine ⟨N,?_⟩
  filter_upwards [w] with z b k n e K d using v z k n e (b k.1 n d.prior) K d

public theorem near (h : ReturnJet.finiteCritical c) (v : c ∉ centers) (a : 0 < R) :
    ∃ N, ∀ᶠ z in 𝓝 c, z ∈ exceptional → ∀ n ≥ N, ∀ K, Clear.Core z n R K → Close z n :=
  (finite_active h v).cover a

public theorem area (h : Close c n) :
    ∃ C : ↑components, period C = n+1 ∧
      dist c (central C).val^2*π ≤ 4608^2 * volume.real C.val := by
  obtain ⟨C,u,t⟩ := h
  refine ⟨C,u,(mul_le_mul_of_nonneg_left (center_estimate C).2 (sq_nonneg _)).trans ?_⟩
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right t measureReal_nonneg

public theorem frequent (h : ∃ᶠ n in atTop, Close c n) : Ample c := by
  obtain ⟨q,m,g⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp h)
  choose C k b using g
  have i : Injective C := fun _ _ e ↦ m.injective
    (Nat.succ.inj ((k _).symm.trans ((congrArg period e).trans (k _))))
  exact ample_of_scores C i (by positivity : (0:ℝ) < 4608^2) (fun j ↦
    (b j).trans (le_mul_of_one_le_right (by positivity) (by simp)))

end
end MandelbrotArea.Periods.Renorm.Expansion
