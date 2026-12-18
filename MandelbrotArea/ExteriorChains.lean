module

public import MandelbrotArea.EscapingSeeds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Disk chains outside the bounded-orbit set

A step is shorter than one eighth of the clearance from the filled
set. All points on the step are in the same complementary region.
Repeated vertices permit an exact count even for shorter chains.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


variable {L M n i j k m : ℕ} {w : ℕ → ℂ}

open Julia Expansion

@[expose] public def Step (c x y : ℂ) :=
  ∀ z ∈ body c, 8*dist y x < dist z x

@[expose] public def Chain (c : ℂ) (n : ℕ) (x y : ℂ) :=
  ∃ w : ℕ → ℂ, w 0 = x ∧ w n = y ∧ ∀ i < n, Step c (w i) (w (i+1))

public lemma Step.stay (l : x ∉ body c) : Step c x x := by
  intro y v
  rw [dist_self,mul_zero]
  exact dist_pos.mpr (fun e ↦ l (e ▸ v))

public lemma Step.out (s : Step c x y) : x ∉ body c := by
  intro e
  have j := s x e
  linarith [dist_self x,dist_nonneg (x:=y) (y:=x)]

public lemma Step.disk (s : Step c x y) :
    closedBall x (4*dist y x) ⊆ (body c)ᶜ := by
  intro z a t
  linarith [s z t,mem_closedBall.mp a,dist_nonneg (x:=y) (y:=x)]

public lemma Step.next (s : Step c x y) : y ∉ body c :=
  s.disk (mem_closedBall.mpr (by linarith [dist_nonneg (x:=y) (y:=x)]))

public lemma Chain.one (s : Step c x y) : Chain c 1 x y := by
  refine ⟨fun i ↦ if i = 0 then x else y,rfl,rfl,fun i t ↦ ?_⟩
  simpa [show i = 0 by omega] using s

public lemma Chain.wait (h : x ∉ body c) (n : ℕ) : Chain c n x x :=
  ⟨fun _ ↦ x,rfl,rfl,fun _ _ ↦ Step.stay h⟩

public lemma Chain.add (u : Chain c n x y) (v : Chain c m y z) : Chain c (n+m) x z := by
  obtain ⟨a,d,e,h⟩ := u
  obtain ⟨b,r,t,l⟩ := v
  let w := fun i ↦ if i ≤ n then a i else b (i-n)
  have A (i) (p : i ≤ n) : w i = a i := ite_eq_left p
  have B (i) (p : n ≤ i) : w i = b (i-n) := by
    rcases p.eq_or_lt with rfl|k
    · simp [w,r,e]
    exact ite_eq_right k.not_ge
  refine ⟨w,(A _ (Nat.zero_le n)).trans d,by rwa [B _ (by omega),Nat.add_sub_cancel_left],
    fun i v ↦ ?_⟩
  by_cases p : i < n
  · rw [A _ p.le,A _ p]
    exact h _ p
  rw [B _ (by omega),B _ (by omega),show i+1-n=i-n+1 by omega]
  exact l _ (by omega)

public lemma Chain.pad (u : Chain c n x y) (a : y ∉ body c) (l : n ≤ m) : Chain c m x y :=
  Nat.add_sub_of_le l ▸ u.add (Chain.wait a (m-n))

@[expose] public def Follow (c x y : ℂ) (m : ℕ) :=
  ∀ n : ℕ, ∀ z : ℂ, (quad c)^[n] z = x →
    ∃ u, (quad c)^[n] u = y ∧ Chain c m z u

public lemma Follow.trans (u : Follow c x y n) (v : Follow c y z m) :
    Follow c x z (n+m) := by
  intro i w e
  obtain ⟨a,h,k⟩ := u i w e
  obtain ⟨b,j,l⟩ := v i a h
  exact ⟨_,j,k.add l⟩

end
end MandelbrotArea.Periods.Renorm.Separation
