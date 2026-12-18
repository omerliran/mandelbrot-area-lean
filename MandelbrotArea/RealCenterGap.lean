module

public import MandelbrotArea.ShadowBound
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
For every real level the required center is canonical.
A gap to smaller-period centers now suffices, with no derivative
sum, curvature or complex chart condition in the hypothesis.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

open Renorm Renorm.RealBounds

variable {a c : ℝ} {r : ℝ} {n i j q : ℕ} {g : ℂ → ℂ}

namespace RealCenter

@[expose] public def radius (c a : ℝ) (q : ℕ) :=
  4000000 * (q:ℝ)^2 * dist (c:ℂ) (a:ℂ)

@[expose] public def Free (c a : ℝ) (q : ℕ) :=
  radius c a q ≤ 1 ∧ clear (a:ℂ) (radius c a q) (q-1)

variable (w : Row c q)
include w

public theorem bound (p : Free c w.record.root q) :
    ∃ C : ↑components, Periods.period C = q ∧ (central C).val = (w.record.root:ℂ) ∧
      score c C ≤ 512^2 := by
  have y := w.pos
  let a := w.record.root
  have l : c < a := w.record.leg.lt
  have d : 0 < dist (c:ℂ) (a:ℂ) := dist_pos.mpr (by exact_mod_cast l.ne)
  have v : 0 < radius c a q := by unfold radius; positivity
  have e : critical (q-1) (a:ℂ) = 0 := by
    rw [crit_Q,Nat.sub_add_cancel y,show Q a q = 0 from w.record.hit.vanishes,Complex.ofReal_zero]
  obtain ⟨g,b,k⟩ := moving p.2 (le_refl (q-1)) ((critical_eq _ _).symm.trans e) v
  have h : Anchor (a:ℂ) (radius c a q) (q-1) g := ⟨v,p.1,p.2,b,k⟩
  have u : 4000000 * (↑(q-1:ℕ)+1:ℝ)^2 * dist (c:ℂ) (a:ℂ) ≤ radius c a q := by
    rw [Nat.cast_sub y,Nat.cast_one,sub_add_cancel]
    exact le_rfl
  have s := h.shadow w (h.sub (h.hit u))
  have B := (h.estimate u).trans (mul_le_mul_of_nonneg_left
    (max_le (by norm_num : (1:ℝ) ≤ 128) (s.phase w)) (by norm_num))
  obtain ⟨C,j,f,t⟩ := root_index h.closed h.first
  rw [Nat.sub_add_cancel y] at j
  refine ⟨C,j,f,?_⟩
  rw [score,f,t]
  exact pow_le_pow_left₀ (by positivity) (B.trans (by norm_num)) _

omit w in
public theorem coverage (p : ∃ᶠ q : ℕ in atTop, ∃ w : Row c q,
    Free c w.record.root q) : Ample (c:ℂ) := by
  obtain ⟨q,m,t⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp p)
  have H (j : ℕ) : ∃ C, Periods.period C = q j ∧ score c C ≤ 512^2 := by
    obtain ⟨v,b⟩ := t j
    obtain ⟨C,u,_,r⟩ := bound v b
    exact ⟨C,u,r⟩
  choose C u k using H
  exact ample_of_scores C (fun i j e ↦ m.injective ((u i).symm.trans
    ((congrArg Periods.period e).trans (u j)))) (by norm_num : (0:ℝ) < 512^2)
    fun j ↦ (k j).trans (le_mul_of_one_le_right (by positivity) (by simp))

omit w in
public theorem obstruction (p : ¬ Ample (c:ℂ)) :
    ∀ᶠ q : ℕ in atTop, ∀ w : Row c q, radius c w.record.root q ≤ 1 →
      ∃ t : ℂ, dist t (w.record.root:ℂ) < radius c w.record.root q ∧
      ∃ i < q-1, critical i t = 0 := by
  have e : ∀ᶠ q : ℕ in atTop, ¬ ∃ w : Row c q, Free c w.record.root q :=
    not_frequently.mp (fun b ↦ p (coverage b))
  filter_upwards [e] with q h v u
  by_contra! l
  exact h ⟨v,u,fun t ht i hi ↦ l t (mem_ball.mp ht) i hi⟩

end RealCenter

end
end MandelbrotArea.Rigidity
