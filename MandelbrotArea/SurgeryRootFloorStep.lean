module

public import MandelbrotArea.SurgeryRootFloorWindow
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A local collision gives a shorter derivative comparison
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace RootFloor

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open Gap.PhaseTube Rescaling.Span RootRing
open MandelbrotArea.Univalent MandelbrotArea.Univalent.Punctured
open InitialTube
variable {U₀ : ℕ → ℂ → ℂ} {L₀ : ℝ}
open LastDisk

public theorem step :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c x z : ℂ} {n : ℕ} {r : ℝ}, c ∉ attracting →
      LastDisk.Clear c n r → dist x c ≤ r^2 → dist z c ≤ r^2 →
      ¬InjOn ((quad c)^[n]) (ball z (r^2/(16*B))) →
      ∃ k < n, ∃ x' r', LastDisk.Clear c k r' ∧ dist x' c ≤ r'^2 ∧
        ‖deriv ((quad c)^[k]) x'‖ ≤ ‖deriv ((quad c)^[n]) x‖ := by
  obtain ⟨C,b,G⟩ := LastDisk.large
  let R := Rescaling.width LastDisk.size
  let B := max C (576*R)
  have t : 1 ≤ B := b.trans (le_max_left _ _)
  have o : 1 ≤ R := Rescaling.width_large LastDisk.size_large
  have M : 576*R ≤ B := le_max_right _ _
  refine ⟨B,t,?_⟩
  intro c x z n r s h X Z u
  have p := sq_pos_of_pos h.pos
  have e (i) (l : i < n) (y) (a : y ∈ ball z (r^2)) : (quad c)^[i] y ≠ 0 :=
    h.strict l (by linarith only [mem_ball.mp a,dist_triangle y z c,Z,p])
  obtain ⟨w,m,v,L,W,j,l,g,T⟩ := collision_window p t (one_pos.trans_le o)
    (by linarith only [M,o]) (by norm_num : (0:ℝ) < 1/192)
    (by linarith only [M]) e u
  have Q : dist w c ≤ 33*r^2 := by
    linarith only [mem_ball.mp m,dist_triangle w z c,Z,p]
  have H : C < r^2*Rescaling.speed c j w := by
    linarith only [T,t,show C ≤ B from le_max_left _ _]
  have U := G s h l X Q H
  obtain ⟨k,d⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ n from l)
  have P := LastDisk.next_clear h X Q W LastDisk.radius
    (LastDisk.room LastDisk.charge_one (le_max_right _ _)) d.symm g
  refine ⟨k,by omega,_,_,P,(LastDisk.offset c x j).le,?_⟩
  rw [LastDisk.chain c x d.symm]
  apply le_mul_of_one_le_right (norm_nonneg _)
  have V : 1 < ‖deriv ((quad c)^[j]) x‖*r := by
    apply lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (norm_nonneg _) h.pos.le)
    rwa [one_pow,mul_pow]
  have Y := h.lower s l (by linarith only [X,p] : dist x c ≤ 300*r^2)
  linarith only [V,mul_le_mul_of_nonneg_right Y (norm_nonneg (deriv ((quad c)^[j]) x))]

end RootFloor

end
end MandelbrotArea.Periods.Surgery
