module

public import MandelbrotArea.SegmentCoverage
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Inverse orbits with prescribed signs
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

@[expose] public def word (a : ℝ) (q i : ℕ) := if 0 < Q a (q-(i+1)) then (1:ℝ) else -1

@[expose] public def Signs (σ : ℕ → ℝ) := ∀ i, σ i = 1 ∨ σ i = -1

public lemma word_signs (a : ℝ) (q : ℕ) : Signs (word a q) := by
  intro i
  unfold word
  split <;> simp

@[expose] public def pull (σ : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | i+1 => fun t ↦ σ i * √(pull σ i t - t)

@[expose] public def valid (σ : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  ∀ i < n, t < pull σ i t

public lemma pull_continuous (σ : ℕ → ℝ) (n : ℕ) : Continuous (pull σ n) := by
  induction n with
  | zero => rw [pull];exact continuous_const
  | succ n ih =>
    rw [pull]
    exact continuous_const.mul (ih.sub continuous_id).sqrt

public lemma pull_word (t : ℝ) (q i : ℕ) : pull (word t q) i t = mark q i t := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [pull,mark,ih,word]
    split <;> simp

public lemma pull_eq (p : Signs σ) (h : t < pull σ i t) :
    pull σ i t = pull σ (i+1) t ^ 2 + t := by
  simp only [pull,mul_pow,Real.sq_sqrt (sub_nonneg.mpr h.le)]
  rcases p i with e|e <;> rw [e] <;> ring

public lemma pull_ne (p : Signs σ) (h : t < pull σ i t) :
    pull σ (i+1) t ≠ 0 := by
  rw [pull]
  exact mul_ne_zero (by rcases p i with g|g <;> simp [g]) (Real.sqrt_pos.mpr (sub_pos.mpr h)).ne'

public lemma coincide (p : Signs σ) (h : valid σ n t)
    (m : pull σ n t = t) (l : j ≤ n) :
    Q t (j+1) = pull σ (n-j) t := by
  induction j with
  | zero => simpa [Q,quad] using m.symm
  | succ j ih =>
    rw [Q_next,ih (by omega),show n-j=n-(j+1)+1 by omega,
      ← pull_eq p (h (n-(j+1)) (by omega))]

public lemma hit (p : Signs σ) (h : valid σ n t)
    (m : pull σ n t = t) : Hit t (n+1) := by
  refine ⟨Nat.succ_pos _,?_,?_⟩
  · rw [coincide p h m le_rfl,Nat.sub_self,pull]
  rintro (_|j) l u
  · omega
  · rw [coincide p h m (by omega),show n-j=n-(j+1)+1 by omega]
    exact pull_ne p (h _ (by omega))

public lemma signs_local (p : Signs σ) (h : valid σ n t)
    (m : pull σ n t = t) (l : i < n) : ∀ᶠ u in 𝓝 t, σ i = word u (n+1) i := by
  have v : Q t (n+1-(i+1)) = pull σ (i+1) t := by
    rw [show n+1-(i+1)=(n-(i+1))+1 by omega,coincide p h m (by omega)]
    congr 1
    omega
  have b := (continuous_Q (n+1-(i+1))).continuousAt (x:=t)
  have r := Real.sqrt_pos.mpr (sub_pos.mpr (h _ l))
  simp only [pull] at v
  rcases p i with g|g
  · have e : 0 < Q t (n+1-(i+1)) := by rw [v,g,one_mul]; exact r
    filter_upwards [b.eventually (lt_mem_nhds e)] with u e
    exact g.trans (ite_eq_left (show 0 < Q u _ from e)).symm
  · have e : Q t (n+1-(i+1)) < 0 := by rw [v,g,neg_one_mul]; exact neg_neg_of_pos r
    filter_upwards [b.eventually (gt_mem_nhds e)] with u e
    have a : Q u (n+1-(i+1)) < 0 := e
    simp only [word,g,ite_eq_right (not_lt.mpr a.le)]

public lemma pull_local (p : Signs σ) (h : valid σ n t)
    (m : pull σ n t = t) (l : i ≤ n) : pull σ i =ᶠ[𝓝 t] mark (n+1) i := by
  induction i with
  | zero => exact Eventually.of_forall fun _ ↦ rfl
  | succ i ih =>
    filter_upwards [ih (by omega),signs_local p h m (i:=i) (by omega)] with u a b
    simp only [pull,mark,b,a,word]
    split <;> simp

public lemma crossing (p : Signs σ) (h : valid σ n t) (m : pull σ n t = t) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun x ↦ x - pull σ n x) d t := by
  have v := hit p h m
  have s := endpoint v
  rw [slope,v.slope.deriv,Nat.add_sub_cancel] at s
  have y : 0 < 1 - Segment.v (n+1) n t :=
    pos_of_mul_pos_right (s.trans_gt v.positive) (sq_nonneg _)
  refine ⟨_,y,?_⟩
  have a := velocity (at_center v) (i:=n) (Nat.lt_succ_self _)
  exact ((hasDerivAt_id' t).sub a).congr_of_eventuallyEq
    (EventuallyEq.rfl.sub (pull_local p h m (i:=n) le_rfl))

end Radical

end
end MandelbrotArea.Rigidity.Segment
