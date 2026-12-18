module

public import MandelbrotArea.SurgeryPeakTubeScale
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
# A window at a real preimage retaining the physical speed estimate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace PeakTube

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

public theorem centered (a : (quad c)^[n] x = 0) (b : (quad c)^[n] y = 0)
    (e : y ≠ x) (h : ∀ i < n, ∀ z ∈ ball x r, (quad c)^[i] z ≠ 0)
    (t : 144 ≤ B) (f : rootCost B * dist y x < r) :
    ∃ w ∈ ball x r, (quad c)^[n] w = 0 ∧ ∃ v U₀,
      Window c n w v U₀ (Rescaling.width B) (1/192) ∧
      ∀ i < n, Rescaling.slope U₀ i = 1 → 1 < 8*r*Rescaling.speed c i w := by
  let S := {z | (quad c)^[n] z = 0}
  have g : S.Finite := (zeros_finite c n).subset (fun _ t ↦ ⟨_,le_rfl,t⟩)
  let A := 576*Rescaling.width B
  have H := width_large t
  have k : 1 ≤ A := by unfold A; linarith only [H]
  have m := margin_one k
  have o := one_le_pow₀ m (n:=2)
  obtain ⟨w,W,z,Z,v,d,t',j⟩ := Rescaling.select g a b e o f
  have s : Spacing c n w ((margin A)^2) (dist z w) :=
    ⟨W,o,v,fun i u _ a ↦ h i u _ (t' a),
      fun _ e b _ _ z ↦ j _ b e _ z⟩
  obtain ⟨J,u,L,_,⟨i,l,I⟩,_⟩ := s.maximum m (le_refl (margin A)) (by linarith only [k]) Z rfl
  obtain ⟨v',U,h'⟩ := s.centered k (by norm_num : (0:ℝ) < 1/192) (one_pos.trans_le H)
    (by unfold A; linarith only [H]) (by unfold A; linarith) Z rfl
  have N : z ∈ ball x r := t' (mem_ball.mpr
    (by linarith only [v,le_mul_of_one_le_left v.le o]))
  have Y : dist z w ≤ 2*r := by
    linarith only [mem_ball.mp N,d,dist_triangle_right z w x]
  refine ⟨w,mem_ball.mpr d,W,v',U,h',?_⟩
  intro j a b
  have D : J ≤ Rescaling.speed c j w := I ▸ maximum h' a b l
  have J₀ := (mul_nonneg (show 0 ≤ rootCost B by linarith only [rootCost_one t]) dist_nonneg).trans_lt f
  linarith only [L,mul_le_mul_of_nonneg_right Y u.le,mul_le_mul_of_nonneg_left D J₀.le]

end PeakTube

end
end MandelbrotArea.Periods.Surgery
