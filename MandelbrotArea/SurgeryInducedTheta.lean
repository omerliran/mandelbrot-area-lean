module

public import MandelbrotArea.SurgeryInducedTrap
public import MandelbrotArea.OptimalOrbit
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
# The dynamic derivative in conformal-radius units
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Induced

open scoped ComplexConjugate
open Visits

variable {T W D : Set ℂ} {q p : ℕ} {F G : ℂ → ℂ}

variable {P : Coordinates T}

public theorem Pull.closed (branch : Pull P c x y n R g)
    (d : c ∉ test n) (u : 0 < b) (v : b ≤ 1) :
    b*‖deriv g 0‖ ≤ (1+b)^2*(P.sep x y+b*R) := by
  have s : Continuous (fun t : ℝ ↦ t*‖deriv g 0‖) := by fun_prop
  have a : Continuous (fun t : ℝ ↦ (1+t)^2*(P.sep x y+t*R)) := by fun_prop
  exact le_of_tendsto_of_tendsto
    ((s.tendsto b).mono_left nhdsWithin_le_nhds)
    ((a.tendsto b).mono_left nhdsWithin_le_nhds)
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT u)).mono (fun _ h ↦ branch.limit d h.1 (h.2.trans_le v)))

@[expose] public def theta (P : Coordinates T) (c : ℂ) (q i : ℕ) :=
  ‖dyn c (i*q)‖ * P.rad c / P.rad (critical (i*q) c)

public lemma theta_nonneg (P : Coordinates T) (c : ℂ) (q i : ℕ) :
    0 ≤ theta P c q i := by unfold theta Coordinates.rad;positivity

public lemma Pull.relate (l : i ≤ n)
    (branch : Pull P c (critical (i*q) c) (critical (n*q) c) ((n-i)*q) R g) :
    ‖deriv g 0‖ * theta P c q n = R * theta P c q i := by
  have d := branch.slope
  have f := P.positive branch.source
  have h := P.positive branch.target
  unfold theta
  rw [chain_rule (Nat.mul_le_mul_right q l),← Nat.sub_mul,norm_mul]
  field_simp
  linear_combination ‖dyn c (i*q)‖ * P.rad c * d

end Induced

end
end MandelbrotArea.Periods.Surgery
