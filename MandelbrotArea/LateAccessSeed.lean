module

public import MandelbrotArea.LateAccessWindow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A coherent system of lifts for every marked block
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

/-- Choose a mark of minimal real part, then head strictly left
and straighten to the negative real axis. This seed imposes no
additional avoidance beyond the original marks. -/
public theorem simple_seed (m : ℕ) (x : ℂ) :
    ∃ a : C(ℝ,ℂ), FromMark (labels m x) a ∧
      (∀ᶠ t : ℝ in atTop, a t = -(t:ℂ)) ∧ InjOn a (Ici 0) := by
  have f : (labels m x).Finite := (finite_Iic m).image (fun i => (quad x)^[i] 0)
  have mem : (0:ℂ) ∈ labels m x := ⟨0,Nat.zero_le m,rfl⟩
  obtain ⟨z,h,k⟩ := Set.exists_min_image _ Complex.re f ⟨_,mem⟩
  have p : z.re ≤ 0 := k _ mem
  let r (t : ℝ) := min (z.re-t/2) (-t)
  let j (t : ℝ) := max (1-t) 0 * z.im
  have c : Continuous r := by unfold r; fun_prop
  have d : Continuous j := by unfold j; fun_prop
  let a : C(ℝ,ℂ) := ⟨fun t => (r t:ℂ) + (j t:ℂ)*Complex.I,by fun_prop⟩
  have re (t : ℝ) : (a t).re = r t := by simp [a]
  have anti : StrictAnti r := by
    intro u v y
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith only [y]))
      (lt_of_le_of_lt (min_le_right _ _) (neg_lt_neg y))
  have start : a 0 = z := by
    apply Complex.ext <;> simp [a,j,r,min_eq_left p]
  refine ⟨a,⟨start.symm ▸ h,?_⟩,?_,?_⟩
  · intro t o l
    have b' := k _ l
    rw [← start,re,re] at b'
    exact (anti o).not_ge b'
  · filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (-2*z.re)] with t o l
    have u : r t = -t := min_eq_right (by linarith only [l])
    have v : j t = 0 := by unfold j; rw [max_eq_right (by linarith only [o]),zero_mul]
    simp [a,u,v]
  intro y _ w _ e
  exact anti.injective ((re y).symm.trans ((congrArg Complex.re e).trans (re w)))

/-- Every marked block admits a coherent inverse sequence with a
disjoint p-window at every sufficiently late time. -/
public theorem MarkedBlock.has_slits (h : MarkedBlock r b m n x ψ φ s G k P) :
    ∃ β : ℕ → C(ℝ,ℂ), Rays m x P β ∧ ∀ᶠ i in atTop, Slits m x β i := by
  obtain ⟨a,v,w,g⟩ := simple_seed m x
  obtain ⟨β,t,_,l⟩ := h.slits v w g
  exact ⟨β,t,l⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
