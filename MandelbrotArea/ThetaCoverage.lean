module

public import MandelbrotArea.InverseSums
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
The coverage criterion in terms of explicit inverse derivative sums.
Only the tests on the selected orbit remain. For real parameters
the selection is automatic.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Backward

variable {a c z t : ℂ} {r R K : ℝ} {i n q : ℕ}
    {g f : ℂ → ℂ} {x v : ℕ → ℂ} {E : ℕ → ℝ}

open Renorm Renorm.RealBounds

@[expose] public def Good (c z : ℂ) (n : ℕ) :=
  partialSum c z n ≠ 0 ∧ theta c z n < 1

public theorem theta_coverage (p : 0 < R) (h : ∃ᶠ n : ℕ in atTop, ∃ z, Lands c z n ∧
    c ≠ z ∧ Good c z n ∧ phaseValue c n z ≤ R) : Ample c := by
  refine coverage (K := 3) p (h.mono ?_)
  intro n hn
  obtain ⟨z,d,l,b,v⟩ := hn
  exact ⟨z,d.fit l b.1 b.2,v⟩

@[expose] public def chartTest (c : ℂ) (n : ℕ) (δ : ℝ) :=
  ∃ U V φ ψ z, Level c (n+1) U V ∧ Charts c n U V φ ψ ∧
    δ ≤ 1-‖inclusion φ ψ 0‖ ∧ z ∈ quad c '' U ∧ (quad c)^[n] z = 0 ∧ Good c z n

public theorem chart_coverage {δ : ℝ} (p : 0 < δ)
    (h : ∃ᶠ n : ℕ in atTop, chartTest c n δ) : c ∈ exceptional ∧ Ample c := by
  have u : UnboundedLevels c := frequently_atTop.mpr fun i ↦ by
    obtain ⟨n,d,U,V,_,_,_,l,_⟩ := frequently_atTop.mp h i
    exact ⟨n+1,by omega,U,V,l⟩
  refine level_coverage (K := 3) p (h.mono ?_)
  intro n t
  obtain ⟨U,V,φ,ψ,z,w,f,k,g,e,l⟩ := t
  have a : Lands c z n := by
    refine ⟨e,?_⟩
    intro i hi d
    have y := f.tail_injective.deriv_ne_zero f.first_open g (iterate_entire c n z (mem_univ _))
    rw [(state c z n).2.deriv,precritical_zero hi d] at y
    exact y rfl
  have b : c ≠ z := fun j ↦ u.infinite.no_center n (by
    rw [critical_eq,congrArg ((quad c)^[n]) j,e])
  exact ⟨U,V,φ,ψ,z,w,f,k,g,e,a.fit b l.1 l.2⟩

public theorem shadow_fit {u : ℝ} (w : Row u q) (s : Shadow u q z) (b : Good u z (q-1)) :
    Fits u z (q-1) 3 := by
  have d : Lands u z (q-1) := ⟨s.ends,fun _ ↦ s.nonzero⟩
  exact d.fit (fun h ↦ (s.right w).ne (by rw [← h,Complex.ofReal_re])) b.1 b.2

public theorem real_theta {u : ℝ} (h : ∃ᶠ q in atTop, Row u q ∧
    ∃ z, Shadow u q z ∧ Good u z (q-1)) : (u:ℂ) ∈ exceptional ∧ Ample u := by
  refine real_coverage (K := 3) (h.mono ?_)
  intro q hq
  obtain ⟨w,z,s,b⟩ := hq
  exact ⟨w,z,s,shadow_fit w s b⟩

public theorem real_obstruction {u : ℝ} (h : ¬ Ample u) :
    ∀ᶠ q in atTop, Row u q → ∃! z, Shadow u q z ∧
      (partialSum u z (q-1) = 0 ∨ 1 ≤ theta u z (q-1)) := by
  filter_upwards [real_failure h 3] with q l w
  obtain ⟨z,s,y⟩ := distinguished w
  refine ⟨z,⟨s,?_⟩,fun a b ↦ y _ b.1⟩
  obtain ⟨a,⟨b,f⟩,_⟩ := l w
  by_contra! e
  rw [y _ b] at f
  exact f (shadow_fit w s e)

end Backward

end
end MandelbrotArea.Rigidity
