module

public import MandelbrotArea.DistortionCount
public import MandelbrotArea.OrbitContact
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# One window of exact periods forced by a single derivative
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

open Renorm.Visits
variable {G : ℂ → ℂ} {R : ℝ} {H : ↑components} {E : Finset ℂ}

open Schottky


/-- The first window of length n+1 above the forbidden periods contains
at most one multiple of each possible minimal period. -/
public theorem exact_window (u : clear a R n) (l : i ≤ n)
    (y : x ∈ ball a R) (s : critical (n+i) x = 0) :
    ∃ H : ↑components, (central H).val = x ∧ period H = n+i+1 := by
  obtain ⟨H,rfl,k⟩ := LocalSize.hit s
  refine ⟨H,rfl,(Nat.le_of_dvd (Nat.succ_pos _) k).eq_of_not_lt ?_⟩
  intro b
  have t := Nat.le_of_dvd (Nat.sub_pos_of_lt b) (Nat.dvd_sub k (dvd_refl _))
  have p := period_pos H
  exact u _ y (period H-1) (by omega) (central_hit H).hit

/-- Distinct small preimages across every depth up to the number of
excluded periods force at least as many distinct attracting components.
All their exact periods are specified. -/
public theorem window_count (p : 0 < R) (v : critical n a = 0) (u : clear a R n)
    (I : Finset ℕ) (T : ℕ → Finset ℂ) (l : ∀ i ∈ I, 0 < i ∧ i ≤ n)
    (r : ∀ i ∈ I, ∀ z ∈ T i, (quad a)^[i] z = 0)
    (b : ∀ i ∈ I, ∀ z ∈ T i, 202752*π*(‖dyn a n‖*‖z‖) < R*‖centerDerivative a n‖) :
    ∃ S : Finset ↑components, (∑ i ∈ I, (T i).card) ≤ S.card ∧
      ∀ H ∈ S, (central H).val ∈ ball a R ∧ ∃ i ∈ I, period H = n+i+1 := by
  classical
  obtain ⟨E,k,w⟩ := delayed_count p v u I T l r b
  have f : ∀ x ∈ E, ∃ H : ↑components, (central H).val = x ∧ ∃ i ∈ I, period H = n+i+1 := by
    intro x y
    obtain ⟨d,i,e,t⟩ := w x y
    obtain ⟨H,g,h⟩ := exact_window u (l i e).2 d t
    exact ⟨H,g,i,e,h⟩
  have : Nonempty ↑components := ⟨(LocalSize.hit v).choose⟩
  choose! L s j using f
  have h : InjOn L E := by
    intro x g y d t
    rw [← s x g,← s y d,t]
  refine ⟨E.image L,by rwa [Finset.card_image_iff.mpr h],?_⟩
  intro H y
  obtain ⟨x,d,rfl⟩ := Finset.mem_image.mp y
  exact ⟨by rw [s x d]; exact (w x d).1,j x d⟩

end
end MandelbrotArea.Periods.Distortion
