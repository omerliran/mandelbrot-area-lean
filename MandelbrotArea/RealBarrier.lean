module

public import MandelbrotArea.RealDiameters
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A bounded open region between real points of a continuum

For w outside K and its reflection, ask if (z−w)(z−conj w) admits
a continuous square root on K positive at two prescribed real points.
The answer is locally constant in w, and affirmative near infinity.
A point of the intervening real segment outside K gives a negative
answer by connectedness. This supplies a separation argument without
requiring that the given continuum be invariant under reflection.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


open Doubling
open scoped ComplexConjugate

namespace Barrier

@[expose] public def pair (w z : ℂ) := (z-w)*(z-conj w)

@[expose] public def Lift (K : Set ℂ) (a b : ℝ) (w : ℂ) :=
  ∃ g : ℂ → ℂ, ContinuousOn g K ∧ (∀ z ∈ K, g z ^ 2 = pair w z) ∧
    0 < (g a).re ∧ 0 < (g b).re

@[expose] public def region (K : Set ℂ) (a b : ℝ) :=
  {w : ℂ | (∀ z ∈ K, pair w z ≠ 0) ∧ ¬ Lift K a b w}

variable {v w z : ℂ} {K : Set ℂ} {a b : ℝ}

private lemma pair_real (w : ℂ) (x : ℝ) : pair w x = (Complex.normSq ((x:ℂ)-w):ℂ) := by
  rw [← Complex.mul_conj,map_sub,Complex.conj_ofReal,pair]

private lemma right (p : 0 < z.re) : 0 < (rightRoot z).re ∧ (rightRoot z)^2 = z := by
  obtain ⟨x,hx,rfl⟩ := right_choice p
  rw [right_square hx]
  exact ⟨hx,rfl⟩

private def facing (u v : ℂ) := 0 < u.re*v.re + u.im*v.im

private lemma facing.symm {u v : ℂ} (q : facing u v) : facing v u := by
  unfold facing at *
  linarith

private lemma facing.ne {u v : ℂ} (q : facing u v) : v ≠ 0 := by
  rintro rfl
  simp [facing] at q

private lemma facing.pos {u v : ℂ} (q : facing u v) : 0 < (u/v).re := by
  rw [Complex.div_re,← add_div]
  exact div_pos q (Complex.normSq_pos.mpr q.ne)

private lemma transfer (ha : (a:ℂ) ∈ K) (hb : (b:ℂ) ∈ K)
    (q : ∀ z ∈ K, facing (pair w z) (pair v z)) (l : Lift K a b v) : Lift K a b w := by
  obtain ⟨g,c,e,u,t⟩ := l
  let R := fun z ↦ pair w z / pair v z
  have h (z) (hz : z ∈ K) : 0 < (R z).re := (q _ hz).pos
  have m : ContinuousOn (rightRoot ∘ R) K := by
    apply continuousOn_of_forall_continuousAt
    intro z hz
    have r : ContinuousAt R z := ContinuousAt.div (by unfold pair; fun_prop)
      (by unfold pair; fun_prop) (q _ hz).ne
    exact (right_analytic (h z hz)).continuousAt.comp r
  have y (x : ℝ) (hx : (x:ℂ) ∈ K) (p : 0 < (g x).re) :
      0 < (g x * rightRoot (R x)).re := by
    have i : (g x).im = 0 := by
      have s := congrArg Complex.im ((e x hx).trans (pair_real v x))
      rw [sq,Complex.mul_im,Complex.ofReal_im] at s
      exact (mul_eq_zero.mp (by linarith : (g x).re*(g x).im = 0)).resolve_left p.ne'
    rw [Complex.mul_re,i,zero_mul,sub_zero]
    exact mul_pos p (right (h _ hx)).1
  refine ⟨fun z ↦ g z * rightRoot (R z),c.mul m,?_,y _ ha u,y _ hb t⟩
  intro z hz
  rw [mul_pow,e _ hz,(right (h _ hz)).2]
  exact mul_div_cancel₀ _ (q _ hz).ne

private lemma local_same (k : IsCompact K) (ha : (a:ℂ) ∈ K) (hb : (b:ℂ) ∈ K)
    (p : ∀ z ∈ K, pair v z ≠ 0) :
    ∀ᶠ w in 𝓝 v, (w ∈ region K a b ↔ v ∈ region K a b) := by
  let W := {u : ℂ × ℂ | facing (pair u.1 u.2) (pair v u.2)}
  have o : IsOpen W := by
    apply isOpen_lt continuous_const
    unfold pair
    fun_prop
  have m : {v} ×ˢ K ⊆ W := by
    rintro ⟨w,z⟩ ⟨hw,hz⟩
    change w = v at hw
    subst w
    have a := Complex.normSq_pos.mpr (p z hz)
    rw [Complex.normSq_apply] at a
    exact a
  obtain ⟨A,B,r,_,l,d,s⟩ := generalized_tube_lemma isCompact_singleton k o m
  filter_upwards [r.mem_nhds (l (mem_singleton v))] with w hw
  have f : ∀ z ∈ K, facing (pair w z) (pair v z) := fun z hz ↦
    s (show (w,z) ∈ A ×ˢ B from ⟨hw,d hz⟩)
  exact ⟨fun a ↦ ⟨p,fun x ↦ a.2 (transfer ha hb f x)⟩,
    fun a ↦ ⟨fun z hz ↦ (f _ hz).symm.ne,fun x ↦ a.2 (transfer ha hb (fun z hz ↦ (f z hz).symm) x)⟩⟩

public lemma isOpen (k : IsCompact K) (ha : (a:ℂ) ∈ K) (hb : (b:ℂ) ∈ K) :
    IsOpen (region K a b) := by
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  filter_upwards [local_same k ha hb hv.1] with w hw
  exact hw.mpr hv

public lemma edge (k : IsCompact K) (ha : (a:ℂ) ∈ K) (hb : (b:ℂ) ∈ K)
    (h : w ∈ frontier (region K a b)) : w ∈ K ∨ conj w ∈ K := by
  by_contra! e
  have s : ∀ z ∈ K, pair w z ≠ 0 := fun z hz ↦ mul_ne_zero
    (sub_ne_zero.mpr fun q ↦ e.1 (q ▸ hz)) (sub_ne_zero.mpr fun q ↦ e.2 (q ▸ hz))
  have m := (isOpen k ha hb).interior_eq
  have n : w ∉ region K a b := by rw [← m]; exact h.2
  apply n
  obtain ⟨x,hx,i⟩ := (mem_closure_iff_frequently.mp h.1).and_eventually
    (local_same k ha hb s) |>.exists
  exact i.mp hx

end Barrier

end
end MandelbrotArea.Periods.Renorm
