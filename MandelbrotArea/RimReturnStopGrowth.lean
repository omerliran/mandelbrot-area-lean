module

public import MandelbrotArea.RimReturnDoubling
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# The ratio of stopping depths over any fixed band
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

/-- At fixed A < B, the depths of the two stopped inverses have
diverging ratio on every sequence of small first wide pullbacks. -/
public theorem Missing.growth (h : Missing c) (s : InfiniteReturns c)
    (p : 0 < τ) (b : τ ≤ 1/8) (o : 1 < A) (u : A < B) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R S n i j g f}, Contraction.First c R τ n S → R < δ →
      Stop c S n i (B*R) g → Stop c S n j (A*R) f → N*i < j := by
  induction N generalizing A with
  | zero =>
    obtain ⟨δ,x,e⟩ := h.double s p b o u
    refine ⟨δ,x,?_⟩
    intro R S n i j g f a d y z
    have := e a d y z
    omega
  | succ N ih =>
    obtain ⟨C,v,y⟩ := exists_between u
    obtain ⟨δ,x,e⟩ := ih (o.trans v) y
    obtain ⟨η,z,w⟩ := h.double s p b o v
    refine ⟨min δ η,lt_min x z,?_⟩
    intro R S n i j g f a d l k
    have q : R ≤ C*R := le_mul_of_one_le_left a.pos.le (o.trans v).le
    obtain ⟨m,G,E⟩ := stop a q
    have h₁ := e a (lt_min_iff.mp d).1 l E
    have h₂ := w a (lt_min_iff.mp d).2 E k
    have h₃ : i ≤ m := (E.order l a q
      (q.trans (mul_le_mul_of_nonneg_right y.le a.pos.le))).mpr
      ((E.position a q).trans_le (mul_le_mul_of_nonneg_right y.le a.pos.le))
    rw [Nat.succ_mul]
    omega

public theorem coverage_of_stops (s : InfiniteReturns c) (h : ¬PersistentPairs c)
    (p : 0 < τ) (b : τ ≤ 1/8) (o : 1 < A) (u : A < B) (N : ℕ)
    (y : ∀ δ : ℝ, 0 < δ → ∃ R S n i j g f, Contraction.First c R τ n S ∧ R < δ ∧
      Stop c S n i (B*R) g ∧ Stop c S n j (A*R) f ∧ j ≤ N*i) :
    Ample c := by
  by_contra a
  have m := (failure_cases s a).resolve_left h
  obtain ⟨δ,v,k⟩ := m.growth s p b o u N
  obtain ⟨R,S,n,i,j,g,f,t,l,e,w,q⟩ := y δ v
  exact q.not_gt (k t l e w)

public theorem coverage_of_outer_stop (s : InfiniteReturns c) (h : ¬PersistentPairs c)
    (p : 0 < τ) (b : τ ≤ 1/8) (o : 1 < B) (N : ℕ)
    (y : ∀ δ : ℝ, 0 < δ → ∃ R S n i g, Contraction.First c R τ n S ∧ R < δ ∧
      Stop c S n i (B*R) g ∧ n ≤ N*i) :
    Ample c := by
  obtain ⟨A,u,v⟩ := exists_between o
  refine coverage_of_stops s h p b u v N ?_
  intro δ z
  obtain ⟨R,S,n,i,g,t,l,e,w⟩ := y δ z
  obtain ⟨j,f,q⟩ := stop t (le_mul_of_one_le_left t.pos.le u.le)
  exact ⟨R,S,n,i,j,g,f,t,l,e,q,q.le.trans w⟩

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
