module

public import MandelbrotArea.SquaredDepth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From dynamical data to unweighted component coverage

Each level needs only one source coordinate. For a sequence of good
levels the fourth power of the remaining squared radial distance can
decay inversely with the index of the selected level. The selected
levels need not be all levels of the infinite renormalization.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace Charts
variable {c : ℂ} {n : ℕ} {U V : Set ℂ} {φ ψ : ℂ → ℂ} (h : Charts c n U V φ ψ)

include h in
public theorem component_bound (p : 0 ∈ filled ((quad c)^[n+1]) U)
    (k : IsCompact (filled ((quad c)^[n+1]) U)) (e : Return.Pass c n) :
    ∃ z ∈ disk, φ z ∈ filled ((quad c)^[n+1]) U ∧
      IsMaxOn (fun x ↦ ‖x‖) (filled ((quad c)^[n+1]) U) (φ z) ∧
      ∃ C : ↑components, period C = n+1 ∧ score c C * (1-‖z‖^2)^4 ≤ 1152^2 := by
  obtain ⟨z,l,hz,m,a⟩ := h.maximum p k
  obtain ⟨C,pc,r⟩ := e.at_parameter
  refine ⟨z,l,hz,m,C,pc,(mul_le_mul_of_nonneg_right r (by positivity)).trans ?_⟩
  have t := pow_le_pow_left₀
    (show 0 ≤ 72*(‖dyn c (n+1)‖ * (1-‖z‖^2)^2) by positivity)
    (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 72)) 2
  linarith

end Charts

/-- At least one valid choice of a quadratic-like restriction, whose
outermost points lie at a controlled coordinate distance from the edge.
This predicate mentions no parameter other than c. -/
@[expose] public def Inner (c : ℂ) (n : ℕ) (δ : ℝ) :=
  ∃ U V φ ψ, Charts c n U V φ ψ ∧
    QuadraticLike ((quad c)^[n+1]) U V ∧ 0 ∈ filled ((quad c)^[n+1]) U ∧
    IsCompact (filled ((quad c)^[n+1]) U) ∧
    ∀ z ∈ disk, φ z ∈ filled ((quad c)^[n+1]) U →
      IsMaxOn (fun x ↦ ‖x‖) (filled ((quad c)^[n+1]) U) (φ z) →
      δ ≤ (1-‖z‖^2)^4

public theorem Inner.find {c : ℂ} {n : ℕ} {δ : ℝ} (u : Inner c n δ) (h : Return.Pass c n) :
    ∃ C : ↑components, period C = n+1 ∧ score c C * δ ≤ 1152^2 := by
  obtain ⟨U,V,φ,ψ,b,_,p,k,g⟩ := u
  obtain ⟨z,l,hz,m,C,a,r⟩ := b.component_bound p k h
  exact ⟨C,a,(mul_le_mul_of_nonneg_left (g z l hz m) (sq_nonneg _)).trans r⟩

public theorem coverage {c : ℂ} {q : ℕ → ℕ} (inc : StrictMono q) {δ : ℝ} (p : 0 < δ)
    (u : ∀ j, Inner c (q j) (δ/((j:ℝ)+1))) (v : ∀ j, Return.Pass c (q j)) : Ample c := by
  choose C per m using fun j ↦ (u j).find (v j)
  have i : Injective C := fun a b e ↦
    inc.injective (Nat.succ.inj ((per a).symm.trans ((congrArg period e).trans (per b))))
  refine ample_of_scores C i (show 0 < 1152^2/δ by positivity) fun j ↦ ?_
  have t := m j
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at t
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  exact t

public theorem coverage_frequently {c : ℂ} {δ : ℝ} (p : 0 < δ)
    (h : ∃ᶠ n : ℕ in atTop, Inner c n δ ∧ Return.Pass c n) : Ample c := by
  obtain ⟨q,inc,t⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp h)
  refine coverage inc p ?_ (fun j ↦ (t j).2)
  intro j
  obtain ⟨U,V,φ,ψ,b,r,a,k,g⟩ := (t j).1
  exact ⟨U,V,φ,ψ,b,r,a,k,fun z l m w ↦
    (div_le_self p.le (by simp)).trans (g z l m w)⟩

public theorem dynamic_null : volume {c : ℂ | c ∈ M ∧ ∃ (q : ℕ → ℕ) (δ : ℝ),
    StrictMono q ∧ 0 < δ ∧ (∀ j, Inner c (q j) (δ/((j:ℝ)+1))) ∧
      (∀ j, Return.Pass c (q j))} = 0 := by
  refine measure_mono_null ?_ ample_null
  rintro c ⟨m,_,_,i,p,u,v⟩
  exact ⟨m,coverage i p u v⟩

end
end MandelbrotArea.Periods.Renorm
