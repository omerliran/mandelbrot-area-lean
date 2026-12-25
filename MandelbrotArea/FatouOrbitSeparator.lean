module

public import MandelbrotArea.FatouOrbitCluster
public import MandelbrotArea.PeriodicIndex
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.NormNum
import Mathlib.Order.Filter.Curry
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue

/-!
# An entire primitive for an approximate reciprocal of the displacement
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope Tip

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

open Susceptibility

/-- On the compact set, multiply away a linear factor using an entire
separator of the omitted root. The divided difference fills the
apparent singularity exactly. -/
private lemma one_factor (m : x ∉ solid S) (e : 0 < ε) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z ∈ S, ‖(z-x)*g z-1‖ ≤ ε := by
  unfold solid at m
  simp only [mem_ofPred_eq] at m
  push Not at m
  obtain ⟨f,u,B,b,h,l⟩ := m
  have p : 0 < ‖f x‖ := b.trans_lt l
  have v := norm_pos_iff.mp p
  obtain ⟨n,k⟩ := exists_pow_lt_of_lt_one e ((div_lt_one p).mpr l)
  let a := fun z ↦ (f z/f x)^n
  have d : Differentiable ℂ a := (u.div_const _).pow _
  have r : a x = 1 := by simp [a,div_self v]
  refine ⟨fun z ↦ -dslope a x z,fun z ↦ (d.analyticAt z).dslope.differentiableAt.neg,
    fun z hz ↦ ?_⟩
  have w : (z-x)*dslope a x z = a z-a x := by
    simpa only [smul_eq_mul] using sub_smul_dslope a x z
  rw [mul_neg,w,r,show -(a z-1)-1 = -a z by ring,norm_neg]
  unfold a
  rw [norm_pow,norm_div]
  exact (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (h _ hz) p.le) n).trans k.le

private lemma product_error (v : δ ≤ 1) (a : ‖x-1‖ ≤ δ)
    (b : ‖y-1‖ ≤ δ) : ‖x*y-1‖ ≤ 3*δ := by
  have l : ‖x‖ ≤ 2 := by linarith [norm_sub_norm_le x 1,norm_one (α:=ℂ)]
  rw [show x*y-1 = x*(y-1)+(x-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  linarith [mul_le_mul l b (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]

private lemma factors (T : Finset ℂ) (m : ∀ x ∈ T, x ∉ solid S) (e : 0 < ε) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z ∈ S, ‖(∏ x ∈ T, (z-x))*g z-1‖ ≤ ε := by
  induction T using Finset.induction_on generalizing ε with
  | empty => exact ⟨fun _ ↦ 1,differentiable_const _,by intro z _; simpa using e.le⟩
  | @insert x T hx ih =>
    let δ := min 1 (ε/3)
    have d : 0 < δ := by unfold δ; positivity
    obtain ⟨f,u,a⟩ := one_factor (m _ (Finset.mem_insert_self _ _)) d
    obtain ⟨g,v,b⟩ := ih (fun z hz ↦ m z (Finset.mem_insert_of_mem hz)) d
    refine ⟨fun z ↦ f z*g z,u.mul v,fun z h ↦ ?_⟩
    rw [Finset.prod_insert hx,mul_mul_mul_comm]
    exact (product_error (min_le_left _ _) (a z h) (b z h)).trans
      (by linarith [show δ ≤ ε/3 from min_le_right _ _])

/-- Approximate the reciprocal displacement by a derivative. The
compact set need not have connected complement. Its entire hull
cannot reach a repelling periodic point on the boundary. -/
public theorem reciprocal_primitive (u : Repelling c) (p : 0 < q) (k : IsCompact S)
    (r : S ⊆ interior (body c)) (e : 0 < ε) :
    ∃ A g : ℂ → ℂ, (∀ z, HasDerivAt A (g z) z) ∧
      ∀ z ∈ S, ‖((quad c)^[q] z - z)*g z-1‖ ≤ ε := by
  have m (x : ℂ) (l : x ∈ fixed c q) : x ∉ solid S := by
    intro a
    have v : x ∈ interior (body c) := by
      by_cases b : x ∈ S
      · exact r b
      exact interior_mono ((Envelope.mono (r.trans interior_subset)).trans (body_full c))
        (room a k.isClosed b)
    exact interior_aperiodic u v p ((fixed_iff p).mp l)
  obtain ⟨g,t,b⟩ := factors (fixed c q) m e
  obtain ⟨A,a⟩ := t.isExactOn_univ
  refine ⟨A,g,fun z ↦ a _ (mem_univ z),fun z hz ↦ ?_⟩
  rw [← period_value,fixed_polynomial u p,Lagrange.eval_nodal]
  exact b z hz

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
