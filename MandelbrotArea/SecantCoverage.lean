module

public import MandelbrotArea.OrbitResponse
public import MandelbrotArea.RealScaleGap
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
Finite dynamical tests for the coverage inequality, allowing a
different center at each level. There is no analytic continuation in
parameter space in these tests.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

open Renorm
variable {a c z x : ℂ} {n i m : ℕ} {U V : Set ℂ} {φ ψ g : ℂ → ℂ} {r d δ : ℝ}

variable {K η : ℝ}

public structure Balanced (a c z : ℂ) (n : ℕ) (K η : ℝ) : Prop where
  center : critical n a = 0
  first : ∀ i < n, critical i a ≠ 0
  spent : drift a c z n ≤ K
  pays : η-1 ≤ response a c z n

namespace Balanced
variable (h : Balanced a c z n K η)
include h

public theorem score_bound (p : (quad c)^[n] z = 0) (l : ∀ i < n, stateAt c z i ≠ 0)
    (b : 0 < η) (d : phaseValue c n z ≤ r) :
    ∃ C : ↑components, Periods.period C = n+1 ∧ (central C).val = a ∧
      score c C ≤ (2 * Real.exp (3/2*K) * r / η)^2 := by
  obtain ⟨C,q,f,j⟩ := root_index h.center h.first
  refine ⟨C,q,f,?_⟩
  rw [score,f,j]
  exact pow_le_pow_left₀ (by positivity)
    ((secant_bound h.center h.first p l h.spent h.pays b).trans (by gcongr)) _

public theorem level_score (u : Level c (n+1) U V) (t : Charts c n U V φ ψ)
    (v : δ ≤ 1-‖inclusion φ ψ 0‖) (w : z ∈ quad c '' U) (e : (quad c)^[n] z = 0)
    (p : 0 < δ) (b : 0 < η) :
    ∃ C : ↑components, Periods.period C = n+1 ∧ (central C).val = a ∧
      score c C ≤ (2 * Real.exp (3/2*K) * (524288/δ^14) / η)^2 := by
  refine h.score_bound e (fun i hi k ↦ ?_) b ?_
  · have y := t.tail_injective.deriv_ne_zero t.first_open w (iterate_entire c n z (mem_univ _))
    rw [(state c z n).2.deriv,precritical_zero hi k] at y
    exact y rfl
  · rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le v 14)
      (by unfold phaseValue; positivity)).trans (transported u t w e).2

end Balanced

@[expose] public def secantLevel (c : ℂ) (n : ℕ) (K η δ : ℝ) : Prop :=
  ∃ U V φ ψ a z, Level c (n+1) U V ∧ Charts c n U V φ ψ ∧
    δ ≤ 1-‖inclusion φ ψ 0‖ ∧ z ∈ quad c '' U ∧ (quad c)^[n] z = 0 ∧
    Balanced a c z n K η

public theorem secant_coverage (p : 0 < δ) (b : 0 < η)
    (h : ∃ᶠ n : ℕ in atTop, secantLevel c n K η δ) : c ∈ exceptional ∧ Ample c := by
  obtain ⟨q,m,t⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp h)
  have k : UnboundedLevels c := frequently_atTop.mpr fun i ↦ by
    obtain ⟨U,V,_,_,_,_,v,_⟩ := t i
    exact ⟨q i+1,(m.id_le i).trans (Nat.le_succ _),U,V,v⟩
  have s (i) : ∃ C, Periods.period C = q i+1 ∧
      score c C ≤ (2 * Real.exp (3/2*K) * (524288/δ^14) / η)^2 := by
    obtain ⟨_,_,_,_,_,_,u,d,v,w,e,j⟩ := t i
    obtain ⟨C,r,_,f⟩ := j.level_score u d v w e p b
    exact ⟨C,r,f⟩
  choose C v u using s
  have d : Injective C := fun _ _ e ↦
    m.injective (Nat.succ.inj ((v _).symm.trans ((congrArg Periods.period e).trans (v _))))
  exact ⟨k.infinite.exceptional_mem,ample_of_scores C d
    (show 0 < (2 * Real.exp (3/2*K) * (524288/δ^14) / η)^2 by positivity)
    fun j ↦ (u j).trans (le_mul_of_one_le_right (by positivity) (by simp))⟩

end
end MandelbrotArea.Rigidity
