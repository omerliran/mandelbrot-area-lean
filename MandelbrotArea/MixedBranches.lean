module

public import MandelbrotArea.BranchSeparation
public import MandelbrotArea.ImaginarySize
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Three possible model parameters at every scale

There is an allowed child in every good parent for each symbol in a
countable alphabet. One can alternate between the real model and
the two imaginary models.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Imaginary

public structure Symbol where
  direction : Option Bool
  wait : ℕ

namespace Symbol

@[expose] public def target (a : Symbol) := match a.direction with
  | none => (-2:ℂ)
  | some b => (pole b).t

@[expose] public def count (a : Symbol) := match a.direction with
  | none => 63+a.wait+1
  | some _ => 2*(31+a.wait)+2

public lemma length (a : Symbol) : 64 ≤ a.count := by
  rw [count]
  split <;> omega

public lemma ext {a b : Symbol} (h : a.direction = b.direction) (l : a.count = b.count) :
    a = b := by
  rcases a with ⟨u,i⟩
  rcases b with ⟨v,j⟩
  change u = v at h
  subst v
  simp only [count] at l
  cases u <;> simp at * <;> omega

public lemma target_gap {a b : Symbol} (e : a.direction ≠ b.direction) :
    2 ≤ ‖a.target-b.target‖ := by
  suffices k : 4 ≤ ‖a.target-b.target‖^2 by nlinarith [norm_nonneg (a.target-b.target)]
  rw [Complex.sq_norm,Complex.normSq_apply]
  rcases a with ⟨_|⟨_|_⟩,i⟩ <;> rcases b with ⟨_|⟨_|_⟩,j⟩ <;>
    norm_num [target,pole] at *

end Symbol

variable {W : Window} {s c : ℂ} {m : ℕ}

public lemma real_branch (g : W.Good) (l : 63 ≤ m) (p : W.Landing m s) :
    Branch W (m+1) s := by
  refine ⟨g,by linarith [p.near.norm],by omega,fun i hi ↦ ?_,p.finish⟩
  unfold Window.Z
  have t := p.visit.range g (Nat.le_of_lt_succ hi)
  refine ⟨by linarith [t.1],?_⟩
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|u
  · have e := g.value (by linarith [p.near.norm] : ‖s‖ ≤ 4)
      (by linarith [t.2] : ‖W.spine s 0 i‖ ≤ 4)
    rw [← W.spine_next,p.finish,zero_sub,norm_neg] at e
    have k := norm_sub_le (s+W.spine s 0 i^2) s
    rw [add_sub_cancel_left,norm_pow] at k
    nlinarith [p.near.norm,norm_nonneg (W.spine s 0 i)]
  · linarith [(p.visit.middle g u).2]

public structure Chosen (W : Window) (a : Symbol) (s : ℂ) : Prop where
  branch : Branch W a.count s
  close : ‖s-a.target‖ ≤ 1/25
  imaginary : a.direction ≠ none → ‖s-a.target‖ ≤ 1/100 ∧
    1/(3*8^a.count:ℝ) ≤ ‖branch.run.τ‖

public lemma choose_param (g : W.Good) (a : Symbol) : ∃ s, Chosen W a s := by
  rcases a with ⟨_|b,k⟩
  · obtain ⟨s,p⟩ := g.landing_exists (show 10 ≤ 63+k by omega)
    exact ⟨s,real_branch g (by omega) p,p.near,fun e ↦ (e rfl).elim⟩
  · obtain ⟨s,p⟩ := landing_exists g (pole b) (show 5 ≤ 31+k by omega)
    have h : ‖s-(pole b).t‖ ≤ 1/100 := p.near
    exact ⟨s,p.branch g (by omega),h.trans (by norm_num),fun _ ↦ ⟨h,p.zoom g (by omega)⟩⟩

public abbrev GoodWindow := {W : Window // W.Good}

namespace Symbol
variable (a : Symbol) (V : GoodWindow)

public def center : ℂ := Classical.choose (choose_param V.property a)
public lemma spec : Chosen V.val a (a.center V) := Classical.choose_spec (choose_param V.property a)
public def child : GoodWindow := ⟨(a.spec V).branch.child,(a.spec V).branch.child_good⟩

public lemma periods : (a.child V).val.q = V.val.q*(a.count+1) :=
  (a.spec V).branch.periods

public lemma nested : (a.child V).val.box ⊆ V.val.box := (a.spec V).branch.nested

public lemma small : ‖(a.child V).val.t‖ ≤ ‖V.val.t‖ * (1/1000000) := by
  change ‖V.val.t*(a.spec V).branch.run.τ‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (a.spec V).branch.thin (norm_nonneg _)

public lemma scale (p : a.direction ≠ none) :
    ‖V.val.t‖ * (1/(3*8^a.count)) ≤ ‖(a.child V).val.t‖ := by
  change _ ≤ ‖V.val.t*(a.spec V).branch.run.τ‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((a.spec V).imaginary p).2 (norm_nonneg _)

public lemma coord (p : c ∈ (a.child V).val.box) :
    ∃ z, c = V.val.param z ∧ ‖z-a.target‖ ≤ 1/20 ∧
      (a.direction ≠ none → ‖z-a.target‖ ≤ 1/50) ∧ Seated V.val a.count z ∧ Band c V.val.q a.count := by
  obtain ⟨z,h,k,t⟩ := (a.spec V).branch.seated p
  have r := norm_bridge z (a.center V) a.target
  exact ⟨z,h,by linarith [(a.spec V).close],fun e ↦ by linarith [((a.spec V).imaginary e).1],t⟩

end Symbol

end Imaginary

end
end MandelbrotArea.Periods.Renorm
