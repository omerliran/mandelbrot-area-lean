module

public import MandelbrotArea.SolidDisk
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform tests for membership near a compact set

An entire function small on A and uniformly bounded on H detects
each point of H sufficiently near A but outside A. The test can vary
with the point. A Schwarz estimate rules out a transition inside H.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}

@[expose] public def Separated (A H : Set ℂ) (M : ℝ) (x : ℂ) :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z ∈ A, ‖f z‖ ≤ 1) ∧
    (∀ z ∈ H, ‖f z‖ ≤ M) ∧ 2 < ‖f x‖

public structure Tested (A H : Set ℂ) : Prop where
  compact : IsCompact A
  sub : A ⊆ H
  test : ∃ M : ℝ, 1 ≤ M ∧ ∃ U, IsOpen U ∧ A ⊆ U ∧
    ∀ x ∈ U, x ∈ H → x ∉ A → Separated A H M x

public lemma Separated.larger (u : Separated A H r x) (k : r ≤ R) :
    Separated A H R x := by
  obtain ⟨f,d,h,t,b⟩ := u
  exact ⟨f,d,h,fun z m ↦ (t z m).trans k,b⟩

public lemma witness (a : x ∉ solid A) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z ∈ A, ‖f z‖ ≤ 1) ∧ 2 < ‖f x‖ := by
  unfold solid at a
  simp only [mem_ofPred_eq] at a
  push Not at a
  obtain ⟨f,h,r,p,m,d⟩ := a
  obtain ⟨R,y,b⟩ := exists_between d
  have u := p.trans_lt y
  let g := fun z ↦ f z/(R:ℂ)
  have e (z) : ‖g z‖ = ‖f z‖/R := by
    unfold g
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos u]
  obtain ⟨n,v⟩ := pow_unbounded_of_one_lt 2 ((one_lt_div u).mpr b)
  refine ⟨fun z ↦ g z ^ n,(h.div_const (R:ℂ)).pow n,fun z a ↦ ?_,?_⟩
  · rw [norm_pow,e]
    exact pow_le_one₀ (by positivity) ((div_le_one u).mpr ((m z a).trans y.le))
  · rwa [norm_pow,e]

public lemma uniform (h : IsCompact H) (k : IsCompact S) (m : ∀ x ∈ S, x ∉ solid A) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ S, Separated A H M x := by
  apply k.induction_on (p:=fun B ↦ ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ B, Separated A H M x)
  · exact ⟨1,le_rfl,fun _ a ↦ a.elim⟩
  · rintro B C u ⟨M,r,d⟩
    exact ⟨M,r,fun x b ↦ d x (u b)⟩
  · rintro B C ⟨M,p,v⟩ ⟨N,_,w⟩
    exact ⟨max M N,p.trans (le_max_left _ _),fun x t ↦ t.elim
      (fun b ↦ (v x b).larger (le_max_left _ _)) (fun a ↦ (w x a).larger (le_max_right _ _))⟩
  · intro x hx
    obtain ⟨f,d,l,e⟩ := witness (m x hx)
    obtain ⟨M,y⟩ := h.exists_bound_of_continuousOn d.continuous.continuousOn
    exact ⟨{z | 2 < ‖f z‖},mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const d.continuous.norm).mem_nhds e),
      max 1 M,le_max_left _ _,fun _ u ↦ ⟨f,d,l,fun i a ↦ (y i a).trans
        (le_max_right _ _),u⟩⟩

public lemma Tested.thick (t : Tested A H) (a : x ∈ A) (h : x ∈ interior H) :
    x ∈ interior A := by
  obtain ⟨M,p,U,o,s,m⟩ := t.test
  obtain ⟨r,v,w⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have b : 0 < M := by linarith
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (inter_mem (o.mem_nhds (s a)) (inter_mem (ball_mem_nhds x v)
    (ball_mem_nhds x (show 0 < r/(2*M) by positivity)))) ?_
  rintro y ⟨k,e,u⟩
  by_contra z
  obtain ⟨f,d,l,j,g⟩ := m y k (w e) z
  have c : MapsTo f (ball x r) (closedBall (f x) (2*M)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [j z (w hz),l _ a])
  have q := Complex.dist_le_div_mul_dist_of_mapsTo_ball d.differentiableOn c e
  have i : 2*M/r*dist y x ≤ 1 := by
    field_simp
    linarith [(lt_div_iff₀ (by positivity : 0 < 2*M)).mp (mem_ball.mp u)]
  rw [dist_eq_norm] at q
  linarith [norm_sub_norm_le (f y) (f x),l x a]

end
end MandelbrotArea.Periods.Renorm.Envelope
