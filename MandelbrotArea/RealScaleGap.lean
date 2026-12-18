module

public import MandelbrotArea.ShadowInverse
public import MandelbrotArea.ChartGap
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
A real center-gap criterion expressed in terms of a single
real critical return. There is no multiplier, derivative, chart
depth or preimage spacing in the hypotheses.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

open Renorm Renorm.RealBounds

variable {a c : ℝ} {r : ℝ} {n i j q : ℕ} {g : ℂ → ℂ}
variable {m : ℕ}

namespace RealCenter

@[expose] public def longRadius (c a : ℝ) (m : ℕ) :=
  1000000000000 * (m:ℝ) * dist (c:ℂ) (a:ℂ)

@[expose] public def Test (c a : ℝ) (q m : ℕ) :=
  0 < m ∧ 8*(1/2:ℝ)^m ≤ |Q c q| ∧ longRadius c a m ≤ 1 ∧
  clear (a:ℂ) (longRadius c a m) (q-1)

variable (w : Row c q)
include w

public theorem scale_bound (t : 1 < q) (p : Test c w.record.root q m) :
    ∃ C : ↑components, Periods.period C = q ∧ (central C).val = (w.record.root:ℂ) ∧
      score c C ≤ 1024^2 := by
  obtain ⟨u,v,b,k⟩ := p
  have y := w.pos
  let a := w.record.root
  have l : c < a := w.record.leg.lt
  have d : 0 < dist (c:ℂ) (a:ℂ) := dist_pos.mpr (by exact_mod_cast l.ne)
  have r : 0 < longRadius c a m := by unfold longRadius; positivity
  have e : critical (q-1) (a:ℂ) = 0 := by
    rw [crit_Q,Nat.sub_add_cancel y,show Q a q = 0 from w.record.hit.vanishes,Complex.ofReal_zero]
  obtain ⟨g,f,j⟩ := moving k (le_refl (q-1)) ((critical_eq _ _).symm.trans e) r
  have h : Anchor (a:ℂ) (longRadius c a m) (q-1) g := ⟨r,b,k,f,j⟩
  have z : 1000000000000 * (m:ℝ) * dist (c:ℂ) (a:ℂ) ≤ longRadius c a m := le_rfl
  have s := h.shadow w (safe_sub r (safe_hit r u z))
  have o : (1/4:ℝ)^m ≤ |Q c q|^2/64 := by
    have i := pow_le_pow_left₀ (by positivity) v 2
    rw [mul_pow,← pow_mul,mul_comm m,pow_mul,show (1/2:ℝ)^2 = 1/4 by norm_num] at i
    linarith
  have B := (h.spaced_estimate (by omega) u ((s.spacing w).mono o) z).trans
    (mul_le_mul_of_nonneg_left (max_le (by norm_num : (1:ℝ) ≤ 128) (s.phase w)) (by norm_num))
  obtain ⟨C,j,f,t⟩ := root_index h.closed h.first
  rw [Nat.sub_add_cancel y] at j
  refine ⟨C,j,f,?_⟩
  rw [score,f,t]
  exact pow_le_pow_left₀ (by positivity) (B.trans (by norm_num)) _

omit w in
public theorem scale_coverage (p : ∃ᶠ q : ℕ in atTop, ∃ w : Row c q, ∃ m,
    Test c w.record.root q m) : Ample (c:ℂ) := by
  have v := p.and_eventually (eventually_gt_atTop 1)
  obtain ⟨q,m,t⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp v)
  have H (j : ℕ) : ∃ C, Periods.period C = q j ∧ score c C ≤ 1024^2 := by
    obtain ⟨⟨w,_,b⟩,d⟩ := t j
    obtain ⟨C,u,_,r⟩ := scale_bound w d b
    exact ⟨C,u,r⟩
  choose C u k using H
  exact ample_of_scores C (fun i j e ↦ m.injective ((u i).symm.trans
    ((congrArg Periods.period e).trans (u j)))) (by norm_num : (0:ℝ) < 1024^2)
    fun j ↦ (k j).trans (le_mul_of_one_le_right (by positivity) (by simp))

omit w in
public theorem scale_obstruction (p : ¬ Ample (c:ℂ)) :
    ∀ᶠ q : ℕ in atTop, ∀ w : Row c q, ∀ m : ℕ, 0 < m → 8*(1/2:ℝ)^m ≤ |Q c q| →
      longRadius c w.record.root m ≤ 1 →
      ∃ t : ℂ, dist t (w.record.root:ℂ) < longRadius c w.record.root m ∧
      ∃ i < q-1, critical i t = 0 := by
  have e : ∀ᶠ q : ℕ in atTop, ¬ ∃ w : Row c q, ∃ m, Test c w.record.root q m :=
    not_frequently.mp (fun b ↦ p (scale_coverage b))
  filter_upwards [e] with q h v m u b k
  by_contra! l
  exact h ⟨v,m,u,b,k,fun t ht i hi ↦ l t (mem_ball.mp ht) i hi⟩

end RealCenter

end
end MandelbrotArea.Rigidity
