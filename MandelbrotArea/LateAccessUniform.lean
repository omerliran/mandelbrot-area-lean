module

public import MandelbrotArea.LateAccessBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A uniform lifetime bound over a compact family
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

public theorem Pulls.replace_start (u : Pulls m x P γ n η) (p : 0 < n)
    (v : Same (labels m x) γ ξ) : Pulls m x P ξ n η := by
  induction u with
  | zero => exact (lt_irrefl _ p).elim
  | @step k β γ w a ih =>
    rcases Nat.eq_zero_or_pos k with rfl|r
    · cases w
      obtain ⟨ρ,e,q⟩ := a.lift
      exact Pulls.zero.step ⟨v.horizontal a.start,a.finish,ρ,e,q.trans v⟩
    exact (ih r).step a

/-- For a compact family whose marked classes are locally constant,
the bounds supplied by finite lifetime are uniform over that family. -/
public theorem Expires.uniform {Y : Type*} [TopologicalSpace Y] {D : Set Y}
    {f : Y → C(I,ℂ)} (e : Expires m x P) (k : IsCompact D)
    (v : ∀ y ∈ D, Horizontal (labels m x) (f y))
    (q : ∀ y ∈ D, ∀ᶠ z in 𝓝 y, Same (labels m x) (f y) (f z)) :
    ∀ᶠ n in atTop, ∀ y ∈ D, ∀ {η}, Pulls m x P (f y) n η → Peripheral (labels m x) η := by
  let B := fun A : Set Y => ∀ᶠ n in atTop, ∀ y ∈ A, ∀ {η},
    Pulls m x P (f y) n η → Peripheral (labels m x) η
  refine k.induction_on (p:=B) (Eventually.of_forall (fun _ y h => (notMem_empty y h).elim))
    ?_ ?_ ?_
  · intro A D sub t
    exact t.mono fun _ r y s => r y (sub s)
  · intro A D t l
    filter_upwards [t,l] with n a d
    intro y g
    rcases g with g|g
    · exact a y g
    exact d y g
  intro y a
  let U := {z | Same (labels m x) (f y) (f z)}
  refine ⟨U,mem_nhdsWithin_of_mem_nhds (q y a),?_⟩
  filter_upwards [e (v y a), eventually_gt_atTop 0] with n u p
  intro z g η w
  exact u (w.replace_start p (Same.symm g))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
