module

public import MandelbrotArea.RimReturnLast
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# An annulus visited simultaneously by every point of a pullback
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

/-- A whole trace in the named annulus, together with uniform control of
all later traces meeting a prescribed bounded multiple of the target. -/
@[expose] public def Crossing (c : ℂ) (S : Set ℂ) (m j : ℕ) (R A B C ε : ℝ) :=
  j < m ∧ (∀ x ∈ S, A*R < ‖(quad c)^[j] x‖ ∧ ‖(quad c)^[j] x‖ < B*R) ∧
  Narrow ((quad c)^[j] '' S) (ε*R) ∧
  ∀ i, j ≤ i → i < m → (∃ y ∈ S, ‖(quad c)^[i] y‖ ≤ C*R) →
    Narrow ((quad c)^[i] '' S) (ε*R)

public theorem Missing.synchronized (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (u : A < B) (k : 0 < κ) (C : ℝ) (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R m S}, 0 < R → R < δ → IsPreconnected S →
      MapsTo ((quad c)^[m]) S (closedBall 0 R) → c ∈ S → ¬Narrow S (κ*R^2) →
      ∃ j, Crossing c S m j R A B C ε := by
  let α := (2*A+B)/3
  let β := (A+2*B)/3
  let η := min ε ((B-A)/4)
  have b : 1 < α := by unfold α;linarith only [t,u]
  have v : α < β := by unfold α β;linarith only [u]
  have r := sub_pos.mpr u
  have x : 0 < η := by unfold η;positivity
  obtain ⟨δ,z,h⟩ := a.last_mark s b v k
  obtain ⟨γ,q,l⟩ := a.final_visits s b v (max β C) x
  refine ⟨min δ γ,lt_min z q,?_⟩
  intro R m S o f d g e w
  obtain ⟨j,y,M,N,V⟩ := h o (lt_min_iff.mp f).1 d g e w c e
  have K := l o (lt_min_iff.mp f).2 d g e V
  have Z := K j le_rfl y ⟨c,e,N.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) o.le)⟩
  have G : η*R ≤ ε*R := mul_le_mul_of_nonneg_right (min_le_left _ _) o.le
  refine ⟨j,y,?_,fun a i b k ↦ (Z a i b k).trans_le G,?_⟩
  · intro y l₀
    have H := Z _ (mem_image_of_mem _ l₀) _ (mem_image_of_mem _ e)
    rw [dist_eq_norm] at H
    have D := (abs_lt.mp ((abs_norm_sub_norm_le _ _).trans_lt H))
    have P : η*R ≤ (B-A)/4*R := mul_le_mul_of_nonneg_right (min_le_right _ _) o.le
    unfold α at M
    unfold β at N
    constructor <;> linarith only [D.1,D.2,P,M,N,mul_pos r o]
  intro i L T Z₀
  obtain ⟨z,j₀,m₀⟩ := Z₀
  have D := K i L T ⟨z,j₀,m₀.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) o.le)⟩
  exact fun a i b k ↦ (D a i b k).trans_le G

/-- The first pullback can be taken with any fixed width threshold. -/
public theorem Missing.all_traces (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (u : A < B) (k : 0 < τ) (C : ℝ) (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R m S}, 0 < R → R < δ → Wide c R τ m S →
      ∃ j, Crossing c S m j R A B C ε := by
  obtain ⟨δ,z,h⟩ := a.synchronized s t u k C p
  refine ⟨δ,z,?_⟩
  intro R m S o f w
  obtain ⟨x,j,y⟩ := w.2.2.2
  exact h o f w.1 (w.2.2.1.mono_right ball_subset_closedBall) w.2.1
    (fun D ↦ y.not_ge (D x j c w.2.1).le)

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
