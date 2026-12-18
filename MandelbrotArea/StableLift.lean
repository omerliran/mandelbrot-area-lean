module

public import MandelbrotArea.ShiftQuotient
public import MandelbrotArea.OrbitEigenvalues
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

/-!
The linearized lift contracts even with errors tending to zero.
Work in the quotient of sequences by the ones tending to zero.
If any of the given sequences survives, their span gives a nonzero
finite-dimensional invariant subspace. Every eigenvalue there would
contradict the center spectrum or the shift spectrum.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a : ℂ} {n i : ℕ} {y : ℕ → Classes}

def op (a : ℂ) : ℕ → Module.End ℂ Classes
  | 0 => LinearMap.id
  | i+1 => (2*critical i a) • (shift.comp (op a i)) + LinearMap.id

lemma commutes (a : ℂ) (i : ℕ) (x : Classes) :
    op a i (shift x) = shift (op a i x) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [op,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,LinearMap.id_apply,ih,map_add,map_smul]

lemma eval {μ : ℂ} {x : Classes} (e : shift x = μ • x) (a : ℂ) (i : ℕ) :
    op a i x = vector a μ i • x := by
  induction i with
  | zero => simp [op,vector]
  | succ i ih =>
    simp only [op,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      LinearMap.id_apply,ih,map_smul,e,vector,add_smul,one_smul,mul_smul]
    rw [smul_comm (vector a μ i) μ]

@[expose] public def Recurs (a : ℂ) (n : ℕ) (y : ℕ → Classes) :=
  ∀ i < n, y (i+1) = (2*critical i a) • shift (y i) + y 0

namespace Recurs
variable (h : Recurs a n y)
include h

lemma orbit (w : i ≤ n) : op a i (y 0) = y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [h i w]
    simp only [op,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      LinearMap.id_apply,ih (by omega)]

lemma kernel (z : y n = 0) :
    Submodule.span ℂ (y '' Iic n) ≤ LinearMap.ker (op a n) := by
  rw [Submodule.span_le]
  rintro _ ⟨i,(l : i ≤ n),rfl⟩
  change op a n (y i) = 0
  have b := (h.orbit le_rfl).trans z
  induction i with
  | zero => exact b
  | succ i ih =>
    rw [h i l,map_add,map_smul,commutes,ih (by omega),map_zero,smul_zero,b,zero_add]

lemma invariant (z : y n = 0) (p : ∀ i < n, critical i a ≠ 0) :
    ∀ x ∈ Submodule.span ℂ (y '' Iic n), shift x ∈ Submodule.span ℂ (y '' Iic n) := by
  let W := Submodule.span ℂ (y '' Iic n)
  have mem (i) (l : i ≤ n) : y i ∈ W := Submodule.subset_span ⟨i,l,rfl⟩
  change W ≤ W.comap shift
  apply Submodule.span_le.mpr
  rintro _ ⟨i,(l : i ≤ n),rfl⟩
  change shift (y i) ∈ W
  rcases l.lt_or_eq with g|rfl
  · apply (W.smul_mem_iff (mul_ne_zero two_ne_zero (p i g))).mp
    rw [eq_sub_iff_add_eq.mpr (h i g).symm]
    exact W.sub_mem (mem _ g) (mem 0 (Nat.zero_le _))
  · rw [z,map_zero]; exact W.zero_mem

end Recurs

public theorem all_zero (p : critical n a = 0) (e : ∀ i < n, critical i a ≠ 0)
    (h : Recurs a n y) (z : y n = 0) (u : i ≤ n) : y i = 0 := by
  let W := Submodule.span ℂ (y '' Iic n)
  let T : Module.End ℂ W := shift.restrict (h.invariant z e)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ ((finite_Iic n).image y)
  by_contra d
  have : Nontrivial W :=
    ⟨⟨⟨y i,Submodule.subset_span ⟨i,u,rfl⟩⟩,0,fun w ↦ d (congrArg Subtype.val w)⟩⟩
  obtain ⟨μ,m⟩ := T.exists_eigenvalue
  obtain ⟨x,l⟩ := m.exists_hasEigenvector
  have t : shift x.val = μ • x.val := congrArg Subtype.val l.apply_eq_smul
  have b : x.val ≠ 0 := fun k ↦ l.2 (Subtype.ext k)
  have w : op a n x.val = 0 := h.kernel z x.property
  rw [eval t] at w
  exact b (no_mode (spectrum p e ((smul_eq_zero.mp w).resolve_right b)) t)

end
end MandelbrotArea.Rigidity
