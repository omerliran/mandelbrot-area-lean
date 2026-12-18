module

public import MandelbrotArea.RimReturnGapRingSuffix
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# The sign-contact times contain arbitrarily separated suffix records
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

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace RootRing
open Rescaling Rescaling.Span
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem ordered (s : InfiniteReturns c) (f : ¬Ample c)
    (p : 0 < η) (q : η < 1) (d : 0 < δ) (t : 1 ≤ T) (u : 1 ≤ A) (b : 0 < m) (r : ℕ) :
    ∃ B : ℝ, T ≤ B ∧ ∀ᶠ k in atTop, ∀ {n : ℕ} {L : ℝ}, Guided c n k L η →
      δ ≤ Contacts.gain c k →
      ∃ I : Finset ℕ, r < I.card ∧ ∀ i ∈ I, i < k ∧ Radial c k i B ∧ Suffix c k i T ∧
        (Exterior c k i B ∨
        ∃ j, Jump c c k B i j ∧ Radial c k j B ∧ Suffix c k j T ∧
          B*‖dyn c (i+1)‖ ≤ ‖dyn c (j+1)‖ ∧
          (m*(Rescaling.gap i j+1) ≤ k ∨ A < ‖dyn c (Rescaling.gap i j+1)‖)) := by
  obtain ⟨C,a,H⟩ := rate
  obtain ⟨D,e,J⟩ := short_or_large b u d
  obtain ⟨K,q₀,W⟩ := SignCross.joint p q
  let U := 1+8*K
  have o : 1 ≤ U := by unfold U;linarith only [q₀]
  let B := max (max C D) (max (max T (512*T^2+1)) (max (scaleCost*T) (U*T)))
  have y : C ≤ B := le_max_of_le_left (le_max_left _ _)
  have L : D ≤ B := le_max_of_le_left (le_max_right _ _)
  have X : max T (512*T^2+1) ≤ B := le_max_of_le_right (le_max_left _ _)
  have z := (le_max_left _ _).trans X
  have w : 512*T^2 < B := by linarith only [(le_max_right _ _).trans X]
  have Z : max (scaleCost*T) (U*T) ≤ B := le_max_of_le_right (le_max_right _ _)
  have h₀ := t.trans z
  have P := one_pos.trans_le h₀
  have α : C*B ≤ B^2 := by rw [sq];exact mul_le_mul_of_nonneg_right y P.le
  refine ⟨B,z,?_⟩
  filter_upwards [SignCross.spectrum s f p q d h₀ r,J s f] with k V F
  intro n M g x
  obtain ⟨I,j,G⟩ := V g x
  obtain ⟨y₀,N,Q⟩ := W s.exceptional_mem.2 g
  have Y := no_short s k
  have M₀ {i : ℕ} (z : Radial c k i B) : Suffix c k i T :=
    H.suffix y t w ((le_max_left _ _).trans Z) ((le_max_right _ _).trans Z)
      s.exceptional_mem.2 Y N.root Q o z
  refine ⟨I,j,?_⟩
  intro i m₀
  obtain ⟨l,_,E⟩ := G i m₀
  refine ⟨l,E,M₀ E,?_⟩
  rcases H l Y (by linarith only [a,y]) P α E with u|⟨j,G,δ,V⟩
  · exact .inl u
  exact .inr ⟨j,G,V,M₀ V,δ,F x L G.scale⟩

end RootRing
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
