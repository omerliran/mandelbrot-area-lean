module

public import MandelbrotArea.RayFoldDescent

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Extend the replacement by the identity outside the strip
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}
 {u₀ t₀ j₀ i₀ : ℕ}  {a₁ a₂ : C(ℝ,ℂ)} {β : ℕ → C(ℝ,ℂ)} {s₁ s₂ t₁ t₂ : ℝ}
  {X Y Z : Set C(I,ℂ)} {ρ τ : C(I,ℂ)} {a' b' : ℂ}
  {α : C(ℝ,ℂ)} {D₁ D₂ : C(ℂ,ℂ)} {A₀ A₁ : I × I → ℂ} {v : I} {w : ℝ → ℝ}
  {C₀ C₁ : ℝ × ℝ → ℂ} {ε : ℝ} {B₀ B₁ : C(Icc (0:ℝ) ε, C(I,ℂ))}
  {O : Set ℂ}
  {R R' : Row L → ℂ}

/-- Push a replacement through the map of the closed strip. The
only multiple fiber is at the initial mark, where all values agree. -/
public theorem Panel.global (h : Panel M S O L R) (k : Reroute M S O L R R') :
    ∃ d : C(ℂ,ℂ), (∀ z, d (R z) = R' z) ∧ ∀ z, z ∉ range R → d z = z := by
  let d (z : ℂ) := if u : z ∈ range R then R' (Classical.choose u) else z
  have away (z) (p : z ∉ range R) : d z = z := dite_eq_right p
  have val (z : Row L) : d (R z) = R' z := by
    have e : R z ∈ range R := mem_range_self z
    rw [show d (R z) = R' (Classical.choose e) from dite_eq_left e]
    have y : R (Classical.choose e) = R z := Classical.choose_spec e
    rcases h.cancel _ _ y with b'|⟨u,v⟩
    · exact congrArg R' b'
    rw [k.fixed _ (fun i => i.1.ne' u),k.fixed _ (fun i => i.1.ne' v)]
    exact y
  have c : Continuous d := by
    apply continuousOn_univ.mp
    refine continuous_from_cover h.proper h.op (image_subset_range _ _) ?_
      continuous_id (fun z _ p => ?_)
    · exact k.co.continuousOn.congr (fun x _ => val x)
    by_cases q : z ∈ range R
    · obtain ⟨x,rfl⟩ := q
      exact (val x).trans (k.fixed x (fun l => p ⟨x,l,rfl⟩))
    exact away _ q
  exact ⟨⟨d,c⟩,val,away⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
