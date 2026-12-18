module

public import MandelbrotArea.MarkedPath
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
Use the two-variable rigidity theorem to prove uniqueness
of the parameter at which a moving preimage meets the diagonal.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a b : ℂ} {r : ℝ} {n i j : ℕ} {g : ℂ → ℂ}

@[expose] public def joinPath (a : ℂ) (g : ℂ → ℂ) : ℕ → ℂ × ℂ → ℂ
  | 0 => fun s ↦ g (s.1+a) + s.2 * ((s.1+a)-g (s.1+a))
  | i+1 => fun s ↦ point g (i+1) (s.1+a)

lemma leftEnd (a : ℂ) (g : ℂ → ℂ) (i : ℕ) (t : ℂ) :
    joinPath a g i (t,0) = point g i (t+a) := by
  cases i with
  | zero => simp [joinPath,point]
  | succ => rfl

lemma stationary {x : ℂ} (e : g (x+a) = x+a) (i : ℕ) (w : ℂ) :
    joinPath a g i (x,w) = critical i (x+a) := by
  cases i with
  | zero => simp [joinPath,e,critical]
  | succ => exact meet e _

lemma inside {t : ℂ × ℂ} (ht : t ∈ bidisk r) (a : ℂ) : t.1+a ∈ ball a r := by
  simpa using (show ‖t.1‖ < r from mem_ball_zero_iff.mp ht.1)

namespace Path

variable (h : Path a r n g)
include h

lemma analytic (p : i ≤ n) : AnalyticOnNhd ℂ (joinPath a g i) (bidisk r) := by
  intro s hs
  have u : AnalyticAt ℂ (fun t : ℂ × ℂ ↦ t.1+a) s := analyticAt_fst.add analyticAt_const
  cases i with
  | zero =>
    have v := (h.pull.ana _ (inside hs a)).comp_of_eq u rfl
    exact v.add (analyticAt_snd.mul (u.sub v))
  | succ i => exact ((marks h.pull p).ana _ (inside hs a)).comp_of_eq u rfl

lemma change_bound (v : 0 < i) (l : i ≤ n) {s : ℂ × ℂ} (t : s ∈ bidisk r) :
    ‖s.2 * ((s.1+a)-g (s.1+a))‖ < ‖g (s.1+a)-point g i (s.1+a)‖ := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp t.2).le
    (norm_nonneg _)).trans_lt (h.near _ v l _ (inside t a))

lemma bound (v : 0 < n) (p : i ≤ n) (s : ℂ × ℂ) (t : s ∈ bidisk r) :
    ‖joinPath a g i s‖ ≤ 8 := by
  cases i with
  | zero =>
    have e := h.change_bound v le_rfl t
    have w : point g n (s.1+a) = 0 := h.pull.ends _ (inside t a)
    rw [w,sub_zero] at e
    have l : ‖g (s.1+a)‖ ≤ 3 := h.control (Nat.zero_le _) (inside t a)
    exact (norm_add_le _ _).trans (by linarith)
  | succ i => exact (h.control p (inside t a)).trans (by norm_num)

lemma apart (p : i < j) (u : j ≤ n) (s : ℂ × ℂ) (t : s ∈ bidisk r) :
    joinPath a g i s ≠ joinPath a g j s := by
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      intro e
      have m := h.change_bound p u t
      rw [← show joinPath a g (j+1) s = point g (j+1) (s.1+a) from rfl,
        ← e,joinPath,sub_add_cancel_left,norm_neg] at m
      exact lt_irrefl _ m
  | succ i =>
    cases j with
    | zero => omega
    | succ j => exact marks_apart h.free h.pull p u _ (inside t a)

public theorem unique (hb : b ∈ ball a r) (e : g b = b) : a = b := by
  rcases n.eq_zero_or_pos with v|v
  · subst n
    have d : g a = 0 := h.pull.ends _ (mem_ball_self h.pos)
    have u : g b = 0 := h.pull.ends _ hb
    exact (h.base.symm.trans d).trans (e.symm.trans u).symm
  have q : Bridge a b (b-a) n r (joinPath a g) := by
    refine ⟨h.pos,by rwa [mem_ball_zero_iff,← dist_eq_norm],fun _ ↦ h.analytic,
      fun _ ↦ h.bound v,fun _ _ ↦ h.apart,?_,?_,?_,?_⟩
    · intro t ht
      cases n with
      | zero => omega
      | succ n => exact h.pull.ends _ (inside ht a)
    · intro i _ w _
      simpa using stationary (a := a) (g := g) (x := 0) (by simpa using h.base) i w
    · intro i _ w _
      simpa using stationary (a := a) (g := g) (x := b-a) (by simpa using e) i w
    · intro i hi t ht
      rw [leftEnd]
      simp only [joinPath,point_succ,one_mul]
      ring
  exact q.rigid

end Path

end
end MandelbrotArea.Rigidity
