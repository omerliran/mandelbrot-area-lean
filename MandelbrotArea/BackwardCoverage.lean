module

public import MandelbrotArea.BackwardBound
public import MandelbrotArea.EndpointCoverage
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
Coverage from precritical data at the parameter itself. The
test on the real line has a uniquely specified input point.
The complex version uses the point selected by the restriction.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Backward

variable {a c z t : ℂ} {r R K : ℝ} {i n q : ℕ}
    {g f : ℂ → ℂ} {x v : ℕ → ℂ} {E : ℕ → ℝ}

open Renorm Renorm.RealBounds

public theorem coverage (p : 0 < R) (h : ∃ᶠ n : ℕ in atTop,
    ∃ z, Fits c z n K ∧ phaseValue c n z ≤ R) : Ample c := by
  obtain ⟨q,m,t⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp h)
  have l (i) : ∃ C, Periods.period C = q i+1 ∧ score c C ≤ (8 * Real.exp K * R)^2 := by
    obtain ⟨z,b,d⟩ := t i
    exact b.score_bound d
  choose C u d using l
  have k : Injective C := fun _ _ e ↦
    m.injective (Nat.succ.inj ((u _).symm.trans ((congrArg Periods.period e).trans (u _))))
  exact ample_of_scores C k (show 0 < (8 * Real.exp K * R)^2 by positivity)
    fun j ↦ (d j).trans (le_mul_of_one_le_right (by positivity) (by simp))

public theorem real_coverage {t : ℝ} (h : ∃ᶠ q in atTop,
    Row t q ∧ ∃ z, Shadow t q z ∧ Fits t z (q-1) K) : (t:ℂ) ∈ exceptional ∧ Ample t := by
  obtain ⟨q,_,w⟩ := frequently_atTop.mp h 0
  refine ⟨w.1.infinite.infinite.exceptional_mem,coverage (K := K) (by norm_num : (0:ℝ) < 128)
    (frequently_atTop.mpr ?_)⟩
  intro i
  obtain ⟨j,b,r,z,m,u⟩ := frequently_atTop.mp h (i+1)
  exact ⟨j-1,by omega,z,u,m.phase r⟩

public theorem real_failure {t : ℝ} (h : ¬ Ample t) (K : ℝ) :
    ∀ᶠ q in atTop, Row t q → ∃! z, Shadow t q z ∧ ¬ Fits t z (q-1) K := by
  have l : ∀ᶠ q in atTop, ¬ (Row t q ∧ ∃ z, Shadow t q z ∧ Fits t z (q-1) K) :=
    not_frequently.mp (fun e ↦ h (real_coverage e).2)
  filter_upwards [l] with q b w
  obtain ⟨z,k,y⟩ := distinguished w
  exact ⟨z,⟨k,fun v ↦ b ⟨w,z,k,v⟩⟩,fun t p ↦ y _ p.1⟩

@[expose] public def FitsLevel (c : ℂ) (n : ℕ) (K δ : ℝ) :=
  ∃ U V φ ψ z, Level c (n+1) U V ∧ Charts c n U V φ ψ ∧
    δ ≤ 1-‖inclusion φ ψ 0‖ ∧ z ∈ quad c '' U ∧ (quad c)^[n] z = 0 ∧ Fits c z n K

public theorem level_coverage {δ : ℝ} (p : 0 < δ)
    (h : ∃ᶠ n : ℕ in atTop, FitsLevel c n K δ) :
    c ∈ exceptional ∧ Ample c := by
  have u : UnboundedLevels c := frequently_atTop.mpr fun i ↦ by
    obtain ⟨n,d,U,V,_,_,_,l,_⟩ := frequently_atTop.mp h i
    exact ⟨n+1,by omega,U,V,l⟩
  refine ⟨u.infinite.exceptional_mem,coverage (K := K) (show 0 < 524288/δ^14 by positivity)
    (h.mono ?_)⟩
  intro n t
  obtain ⟨U,V,φ,ψ,z,w,f,k,g,e,l⟩ := t
  refine ⟨z,l,?_⟩
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le k 14)
    (by unfold phaseValue; positivity)).trans (transported w f g e).2

end Backward

end
end MandelbrotArea.Rigidity
