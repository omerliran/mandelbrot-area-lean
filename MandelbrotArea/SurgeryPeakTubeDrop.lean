module

public import MandelbrotArea.SurgeryPeakTubeTurn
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
# A short terminal segment and a still earlier deep return at every failed fixed gain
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

public theorem forced_large (s : c ∈ exceptional) (f : ¬Ample c)
    (p : 0 < δ) (u : 0 < M) (a : 1 ≤ A) (large₀ : 4096 ≤ A) (q : ℕ) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ M → δ ≤ Contacts.gain c n →
      ∃ j k ℓ, Drop c n j k ℓ q A := by
  obtain ⟨K,T,η,b,t,o,r,F⟩ := stop p
  obtain ⟨C,v,G⟩ := short q t o r
  obtain ⟨Y,J⟩ := turn a b (travelCost δ) M
  obtain ⟨L,_,H⟩ := large b Y t o r
  obtain ⟨B,h,m,w,x,y⟩ := (J.and ((eventually_ge_atTop (100000:ℝ)).and
    ((eventually_ge_atTop (2*(K+1)+1)).and
    ((eventually_ge_atTop (Rescaling.price (travelCost δ) (scaleCost*1^2))).and
      (eventually_ge_atTop (32*(A*C)^2)))))).exists
  have b₀ : 1 ≤ B := by linarith only [m]
  have b₁ := le_self_pow₀ b₀ (by decide : 2 ≠ 0)
  have b₂ : 2*(K+1)+1 ≤ (2*B^2)^2 := by
    have P : 1 ≤ 2*B^2 := by linarith only [b₁,m]
    linarith only [w,b₁,b₀,le_self_pow₀ P (by decide : 2 ≠ 0)]
  have b₃ : Rescaling.price (travelCost δ) (scaleCost*1^2) ≤ 2*B^2 :=
    by linarith only [x,b₀,b₁]
  filter_upwards [F (L:=L) s f u m b₂] with n E
  intro d g
  obtain ⟨z,i,j,k,d₀,Q⟩ := E d g
  have V := h s d Q (H s.2 Q le_rfl)
  have R : (A*C)*‖(quad c)^[j] z‖ < ‖critical j c‖ := by
    have U := separate s Q.pair (decrease large₀ V.input) (decrease large₀ V.output)
    rw [sqsize] at U
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    linarith only [U,mul_le_mul_of_nonneg_right (y.trans b₁) (sq_nonneg ‖(quad c)^[j] z‖)]
  have W : C*‖(quad c)^[j] z‖ < ‖critical j c‖ := by
    linarith only [R,mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans v) a) (norm_nonneg ((quad c)^[j] z))]
  obtain ⟨ℓ,l,e,r⟩ := G s.2 Q b₃ W
  exact ⟨j,k,ℓ,V,l,e,by linarith only [R,mul_le_mul_of_nonneg_left r.le (zero_le_one.trans a)]⟩

end PeakTube

end
end MandelbrotArea.Periods.Surgery
