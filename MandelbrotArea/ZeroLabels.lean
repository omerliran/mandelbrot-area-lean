module

public import MandelbrotArea.NormalizedZeros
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
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Complete labels at every parameter

All moving functions are defined on the same ball. Each preimage
appears in exactly one coordinate and the origin stays regular.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky

public lemma unramified (w : ∀ i < n, (quad c)^[i] z ≠ 0) : mulAt c z n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
    rw [mulAt,orbit]
    change 2 * (orbit c z n).1 * (orbit c z n).2 ≠ 0
    rw [(state _ _ _).1]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (w n (Nat.lt_succ_self _)))
      (ih (fun i u ↦ w i (by omega)))

public lemma at_depth (s : clear b R n) (p : c ∈ ball b R) (h : Pull b R n g) :
    Landing c (g c) n :=
  ⟨h.ends _ p,unramified (fun _ l e ↦ depth_lt s p l le_rfl e (h.ends _ p))⟩

namespace Basis
variable (h : Basis b R n g Y)
include h

public lemma label (p : c ∈ ball b R) (z' : z ∈ zeros c n) :
    ∃ Z ∈ marks b R n g Y, Z c = (z-g c)/(Y c-g c) := by
  obtain ⟨i,q,t⟩ := z'
  obtain ⟨f,k,rfl⟩ := Punctures.extend h.free p q t
  classical
  let Z := fun w ↦ if w ∈ ball b R then coord g Y f w else coord g Y f b
  have d (w) (u : w ∈ ball b R) : Z w = coord g Y f w := ite_eq_left u
  refine ⟨Z,⟨?_,i,q,f,k,fun w v ↦ d w v⟩,d _ p⟩
  intro w v
  exact (ite_eq_right v).trans (d _ (mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp p)))).symm

public theorem labels (p : c ∈ ball b R) :
    Labels (marks b R n g Y) c (g c) (Y c-g c) n 1 := by
  obtain ⟨i,l,w⟩ := h.unit
  refine ⟨h.sub p,⟨i,l,by rw [add_sub_cancel]; exact w.ends _ p⟩,{g c},by simp,?_⟩
  intro j m x e
  by_cases o : x = g c
  · subst x
    exact Or.inl ⟨m.eq_or_lt.resolve_right (fun l ↦ (at_depth h.free p h.origin).earlier l e),
      Finset.mem_singleton_self _⟩
  right
  obtain ⟨Z,k,s⟩ := h.label p (show x ∈ zeros c n from ⟨j,m,e⟩)
  refine ⟨Z,k,fun y ↦ div_ne_zero (sub_ne_zero.mpr o) (h.sub p) (s.symm.trans (congrFun y c)),?_⟩
  rw [s,mul_div_cancel₀ _ (h.sub p),add_sub_cancel]

public theorem actual (p : c ∈ ball b R) (u : Z ∈ marks b R n g Y) :
    g c + (Y c-g c)*Z c ∈ zeros c n := by
  obtain ⟨_,i,l,f,t,k⟩ := u
  rw [k p,coord,mul_div_cancel₀ _ (h.sub p),add_sub_cancel]
  exact ⟨i,l,t.ends _ p⟩

end Basis

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
