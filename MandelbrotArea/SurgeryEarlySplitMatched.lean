module

public import MandelbrotArea.SurgeryEarlySplitWeak
public import MandelbrotArea.RimReturnGapBranchesMatched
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
# A matched inverse from clearance through the requested early interval alone
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace EarlySplit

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
open WideFlat Gap.ContactsAtScale

public theorem matched (b : 1 ≤ B) (e : 0 < ε) :
    ∃ T η θ : ℝ, 1 ≤ T ∧ 0 < η ∧ 0 < θ ∧ ∀ {c : ℂ} {n m : ℕ},
      InfiniteReturns c → Shield c m ‖critical n c‖ B → m ≤ n →
      ((n:ℝ)+1)^3*‖dyn c (n+1)‖ ≤ θ*((m:ℝ)+1)^3 →
      ∃ j < m, ∃ i, θ*((j:ℝ)+1)^3 < ((n:ℝ)+1)^3*‖dyn c (n+1)‖ ∧
        ‖critical n c‖ ≤ 16*(B*Span.scaleCost)*‖critical i c‖ ∧
        Sweep.Branches.Local c n j i T η ε := by
  have u := one_le_mul_of_one_le_of_one_le b Span.scale_one
  obtain ⟨K,k,F⟩ := cap b (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 16) u)
  have k₀ := one_pos.trans_le k
  let δ := min (1/4) (min (ε/2) (ε/K))
  have d : 0 < δ := by unfold δ; positivity
  have t : δ ≤ 1/4 := min_le_left _ _
  have a : 2*δ ≤ ε := by
    linarith only [show δ ≤ ε/2 from (min_le_right _ _).trans (min_le_left _ _)]
  have p : K*δ ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ k₀).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨T,γ,σ,w,g,h,G⟩ := split b d t
  obtain ⟨ξ,z,X⟩ := Sweep.Branches.Power.Flat.local_floor b d
  let θ := min ξ (min σ (γ/8192))
  let η := min γ δ
  have l : η ≤ γ := min_le_left _ _
  have x : θ ≤ σ := (min_le_right _ _).trans (min_le_left _ _)
  have y : θ ≤ γ/8192 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨T,η,θ,w,lt_min g d,by unfold θ; positivity,?_⟩
  intro c n m s sh M V
  obtain ⟨j,J,i,H⟩ := G s sh M (V.trans (mul_le_mul_of_nonneg_right x (by positivity)))
  have W := reflected s.exceptional_mem.2 b sh H g
    (V.trans (mul_le_mul_of_nonneg_right y (by positivity)))
  have U := F s.exceptional_mem.2 sh J t H W
  obtain ⟨R,f,v,A,h₀,r₀,r₁⟩ := H.landing
  have S := H.split
  have P : Shield c j ‖critical n c‖ B := fun q ⟨d',f',q'⟩ ↦ sh q ⟨d',f'.trans J.le,q'⟩
  refine ⟨j,J,i,lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    (X s P r₀ S.prior.le ⟨f,A.chart,A.base⟩),W,⟨S.time,S.prior,S.early,l.trans S.strong,S.late,
      (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans S.lower,
      (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans S.upper⟩,U.trans p,R,f,v,A,
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans r₀,
    r₁.trans (mul_le_mul_of_nonneg_right a (norm_nonneg _)),l.trans h₀⟩

end EarlySplit

end
end MandelbrotArea.Periods.Surgery
