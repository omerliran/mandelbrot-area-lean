module

public import MandelbrotArea.SolidMovement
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
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Continuous roots over a full compact set

A continuous function with finitely many zeros off a compact set
equal to its entire-function hull admits a continuous square root
there. No assumptions are needed on local connectivity or interior.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}

public theorem avoid (k : IsCompact S) (u : solid S ⊆ S) (a : A.Finite)
    (h : Disjoint S A) : Avoid S A := by
  induction A, a using Set.Finite.induction_on with
  | empty => exact empty_avoid k
  | @insert b A e m ih =>
    have d : b ∈ (S ∪ A)ᶜ :=
      fun v ↦ v.elim (fun w ↦ disjoint_left.mp h w (.inl rfl)) e
    obtain ⟨g,o,i,j,K,l,s⟩ := ih (h.mono_right (subset_insert b A))
    have p := k.union m.isCompact
    obtain ⟨R,q⟩ := (p.union l).isBounded.subset_ball 0
    let z : ℂ := R
    have t : z ∉ S ∪ A ∪ K := by
      intro y
      have D := mem_ball_zero_iff.mp (q y)
      rw [show z = (R:ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs] at D
      exact D.not_ge (le_abs_self _)
    have v (x : ℂ) (a : x ∈ (S ∪ A)ᶜ) :
        ∀ᶠ y in 𝓝[(S ∪ A)ᶜ] x, (Avoid S (insert x A) → Avoid S (insert y A)) ∧
          (Avoid S (insert y A) → Avoid S (insert x A)) := by
      obtain ⟨r,c,H⟩ := Metric.mem_nhds_iff.mp (p.isClosed.isOpen_compl.mem_nhds a)
      have L : 0 < r/7 := by positivity
      have B : ball x (7*(r/7)) ⊆ (S ∪ A)ᶜ := by rwa [mul_div_cancel₀ _ (by norm_num : (7:ℝ) ≠ 0)]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x L)] with y w
        using ⟨fun j ↦ move j L B (mem_ball_self L) w,fun j ↦ move j L B w (mem_ball_self L)⟩
    refine (exterior p (add_points k u m)).induction₂'
      (fun x y ↦ Avoid S (insert x A) → Avoid S (insert y A)) v
      (fun _ _ _ _ _ _ f g ↦ g ∘ f) (show z ∈ (S ∪ A)ᶜ from fun a ↦ t (.inl a)) d
      ⟨g,o,i,fun y w ↦ ?_,K,l,s⟩
    exact w.elim (fun a ↦ t (.inr (a ▸ s y))) (j _)

public theorem root (k : IsCompact S) (u : solid S ⊆ S) (d : Continuous f)
    (a : {x | f x = 0}.Finite) (m : ∀ x ∈ S, f x ≠ 0) :
    ∃ g : ℂ → ℂ, Continuous g ∧ ∀ x ∈ S, g x ^ 2 = f x := by
  obtain ⟨r,o,i,j,_⟩ := avoid k u a (disjoint_left.mpr fun _ h ↦ m _ h)
  let F : C(ℂ,ℂ) := ⟨f ∘ r,d.comp o⟩
  obtain ⟨z,v⟩ := IsAlgClosed.exists_pow_nat_eq (F 0) (by decide : 0 < 2)
  obtain ⟨G,⟨_,l⟩,_⟩ := (isCoveringMapOn_npow 2 (𝕜:=ℂ) (by norm_num)
    ).existsUnique_continuousMap_lifts F (a₀:=0) (e₀:=z) v (fun x ↦ j x)
  refine ⟨G,G.continuous,fun x h ↦ ?_⟩
  have c : (G x)^2 = f (r x) := congrFun l x
  rwa [i x h] at c

end
end MandelbrotArea.Periods.Renorm.Envelope
