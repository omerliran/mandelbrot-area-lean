module

public import MandelbrotArea.PrecriticalCoverage
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
On sequences modulo those tending to zero, the forward shift
has no eigenvector of eigenvalue strictly inside the unit disk.
-/

open Filter Function Set Metric MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

public lemma stable {v : ℕ → ℂ} {μ : ℂ} (m : ‖μ‖ < 1)
    (e : Tendsto (fun n ↦ v (n+1) - μ*v n) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε p
  let r := ε/2
  have y := half_pos p
  obtain ⟨N,w⟩ := Metric.tendsto_atTop.mp e (r*(1-‖μ‖)) (mul_pos y (sub_pos.mpr m))
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) m).mul_const ‖v N‖
  rw [zero_mul] at t
  obtain ⟨K,b⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds y))
  have s (j : ℕ) : ‖v (N+j)‖ ≤ r + ‖μ‖^j * ‖v N‖ := by
    induction j with
    | zero => simpa [r] using y.le
    | succ j ih =>
      have k := w (N+j) (by omega)
      rw [dist_zero_right] at k
      rw [← Nat.add_assoc,pow_succ]
      have u := norm_sub_norm_le (v (N+j+1)) (μ*v (N+j))
      rw [norm_mul] at u
      linarith [mul_le_mul_of_nonneg_left ih (norm_nonneg μ)]
  refine ⟨N+K,fun n hn ↦ ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  have l : ‖μ‖^j * ‖v N‖ < ε/2 := b j (by omega)
  rw [dist_zero_right]
  exact (s j).trans_lt (by unfold r; linarith)

@[expose] public def vanishing : Submodule ℂ (ℕ → ℂ) where
  carrier := {f | Tendsto f atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro f g h k
    change Tendsto f atTop (𝓝 0) at h
    change Tendsto g atTop (𝓝 0) at k
    exact show Tendsto (f+g) atTop (𝓝 0) from by simpa using! h.add k
  smul_mem' := by
    intro μ f h
    change Tendsto f atTop (𝓝 0) at h
    exact show Tendsto (μ • f) atTop (𝓝 0) from by simpa using! h.const_smul μ

public abbrev Classes := (ℕ → ℂ) ⧸ vanishing

@[expose] public def shift : Module.End ℂ Classes :=
  let T : Module.End ℂ (ℕ → ℂ) := {
    toFun := fun f n ↦ f (n+1)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  vanishing.mapQ vanishing T (by
    intro f h
    change Tendsto f atTop (𝓝 0) at h
    exact h.comp (tendsto_add_atTop_nat 1))

public theorem no_mode {μ : ℂ} {x : Classes} (m : ‖μ‖ < 1) (e : shift x = μ • x) :
    x = 0 := by
  obtain ⟨f,rfl⟩ := Submodule.Quotient.mk_surjective vanishing x
  apply (Submodule.Quotient.mk_eq_zero vanishing).mpr
  apply stable m
  change (fun n ↦ f (n+1)) - μ • f ∈ vanishing
  rw [← Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_smul,sub_eq_zero]
  exact e

end
end MandelbrotArea.Rigidity
