module

public import MandelbrotArea.RamifiedPrecede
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
# One marked contact constructs the entire analytic lift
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

public structure Single (a : ℂ) (R : ℝ) (q b : ℕ) (f : ℂ → ℂ) : Prop where
  pull : Pull a R q f
  base : f a = a
  unique : ∀ t ∈ ball a R, ∀ i ≤ b, f t = critical i t → i = 0 ∧ a = t

namespace Single
variable (s : Single a R q b f)
include s

public lemma first (p : 0 < R) : FirstHit a q :=
  Marked.first_hit s.pull (mem_ball_self p) s.base

public lemma short (p : 0 < R) : b < q+1 := by
  by_contra! h
  have v := (s.unique _ (mem_ball_self p) _ h (by
    simp only [s.base,critical,(s.first p).hit]; ring)).1
  omega

public theorem construct (m : d ≠ 0) (r : 64*‖d‖ ≤ R)
    (w : f (a+d) = (quad (a+d))^[b+1] z) :
    ∃ g, Lift (param a d) g (q+1+b) ∧ g 1 = z ∧ atStep (param a d) g b 0 = 0 := by
  rw [iterate_succ_apply'] at w
  have t (x) (v : x ∈ ball a R) (e : f x = x) := (s.unique _ v 0 (Nat.zero_le _) e).2
  obtain ⟨y,h,o,y0,j⟩ := root_at s.pull s.base t m r w
  have u (x : ℂ) (v : x ∈ ball (0:ℂ) 8) (i : ℕ) (l : i < b) :
      critical i (param a d x) ≠ y x := by
    intro k
    have e := j x v
    rw [← k,show ∀ a, quad a (critical i a) = critical (i+1) a from fun _ ↦ rfl] at e
    have w := (s.unique _ (inside m r v) (i+1) l e).1
    omega
  obtain ⟨g,ag,v,bg⟩ := precede (fun x _ ↦ param_ana a d x) h u
    (z := z) (by rw [param_one,o])
  refine ⟨g,⟨fun x _ ↦ param_ana a d x,ag,?_,?_⟩,v,(bg _ zero_disk).1.trans y0⟩
  · intro x k
    rw [iterate_add_apply,(bg x k).1,iterate_succ_apply,← j x k]
    exact s.pull.ends _ (inside m r k)
  · intro x k
    have l := zone_in k
    have p : y x ≠ 0 := by
      intro e
      have c := j x l
      rw [e,quad,zero_pow (by decide),zero_add] at c
      exact param_ne m k.1 (t _ (inside m r l) c)
    rw [slope,NeutralCycle.weight_add,
      show point (param a d x) (g x) b = y x from (bg x l).1]
    exact mul_ne_zero (terminal s.pull (inside m r l) (j x l) p) (bg x l).2

end Single

end
end MandelbrotArea.Periods.Ramified
