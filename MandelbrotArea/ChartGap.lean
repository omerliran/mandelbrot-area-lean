module

public import MandelbrotArea.ChartSpacing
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
A coverage estimate using a logarithmic scale of the return.
For a fixed lower bound on target depth, the needed separation
from smaller periods grows only like log of the inverse return
distance, with an absolute additive term.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

open Renorm
variable {a c z x : ℂ} {n i m : ℕ} {U V : Set ℂ} {φ ψ g : ℂ → ℂ} {r d δ : ℝ}

@[expose] public def ScaleGap (c : ℂ) (n : ℕ) (δ : ℝ) : Prop :=
  ∃ U V φ ψ a r g, ∃ m : ℕ, Level c (n+1) U V ∧ Charts c n U V φ ψ ∧
    δ ≤ 1-‖inclusion φ ψ 0‖ ∧ Anchor a r n g ∧ g c ∈ quad c '' U ∧
    0 < m ∧ (1/4:ℝ)^m ≤ ‖critical n c‖^2 * δ^12 / 131072 ∧
    1000000000000*(m:ℝ)*dist c a ≤ r

public theorem ScaleGap.bound (h : ScaleGap c n δ) (y : 0 < δ) :
    ∃ C : ↑components, Periods.period C = n+1 ∧ score c C ≤ (4194304/δ^14)^2 := by
  obtain ⟨U,V,φ,ψ,a,r,g,m,v,b,p,t,hg,u,l,w⟩ := h
  obtain ⟨C,k,d,j⟩ := root_index t.closed t.first
  refine ⟨C,k,?_⟩
  have f := t.pull.ends _ (safe_sub t.pos (safe_hit t.pos u w))
  have s := (spacing_level v b hg f).mono (l.trans (by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ y.le p 12) (sq_nonneg _)) (by norm_num)))
  have i := t.spaced_estimate (by have := v.period; omega) u s w
  have e : phaseValue c n (g c) ≤ 524288/δ^14 := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y.le p 14)
      (by unfold phaseValue; positivity)).trans (transported v b hg f).2
  have q : (1:ℝ) ≤ 524288/δ^14 := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_one₀ y.le (show δ ≤ 1 by linarith [norm_nonneg (inclusion φ ψ 0)])).trans
      (by norm_num)
  rw [score,d,j]
  apply pow_le_pow_left₀ (by positivity)
  exact i.trans ((mul_le_mul_of_nonneg_left (max_le q e)
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring))

public theorem scale_coverage (p : 0 < δ) (h : ∃ᶠ n : ℕ in atTop, ScaleGap c n δ) :
    c ∈ exceptional ∧ Ample c := by
  obtain ⟨q,m,t⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp h)
  have v : UnboundedLevels c := frequently_atTop.mpr fun i ↦ by
    obtain ⟨U,V,_,_,_,_,_,_,k,_⟩ := t i
    exact ⟨q i+1,(m.id_le i).trans (Nat.le_succ _),U,V,k⟩
  choose C per b using fun j ↦ (t j).bound p
  have d : Injective C := fun _ _ e ↦
    m.injective (Nat.succ.inj ((per _).symm.trans ((congrArg Periods.period e).trans (per _))))
  exact ⟨v.infinite.exceptional_mem,ample_of_scores C d
    (show 0 < (4194304/δ^14)^2 by positivity) fun j ↦
    (b j).trans (le_mul_of_one_le_right (by positivity) (by simp))⟩

end
end MandelbrotArea.Rigidity
