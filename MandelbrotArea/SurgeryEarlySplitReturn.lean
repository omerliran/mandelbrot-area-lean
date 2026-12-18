module

public import MandelbrotArea.SurgeryEarlySplitComplement
public import MandelbrotArea.RimReturnGapSweepSplit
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
# A reflected split determined by precritical clearance only up to the prescribed early time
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

public structure Witness (c : ℂ) (n j i : ℕ) (T δ γ : ℝ) : Prop where
  split : Sweep.Split c n j i T γ
  strong_cap : ‖dyn c (j+1)‖ ≤ T
  close : dist (critical j c) (critical n c) < 2*δ*‖critical n c‖
  landing : ∃ R g v, ContactsAtScale.Hit c n j R g v ∧ γ ≤ 1-‖v‖ ∧
    δ*‖critical n c‖ ≤ R ∧ R ≤ 2*δ*‖critical n c‖

public theorem split (b : 1 ≤ B) (d : 0 < δ) (t : δ ≤ 1/4) :
    ∃ T γ θ : ℝ, 1 ≤ T ∧ 0 < γ ∧ 0 < θ ∧ ∀ {c : ℂ} {n m : ℕ},
      InfiniteReturns c → Shield c m ‖critical n c‖ B → m ≤ n →
      ((n:ℝ)+1)^3*‖dyn c (n+1)‖ ≤ θ*((m:ℝ)+1)^3 →
      ∃ j < m, ∃ i, Witness c n j i T δ γ := by
  obtain ⟨η,θ,p,e,F⟩ := encounter b d t
  let M := 128*(B*Span.scaleCost)*B*4
  have u := one_pos.trans_le b
  have u₀ := one_pos.trans_le Span.scale_one
  have h : 0 < M := by unfold M; positivity
  let T := max (2+4*M) (32/η^2)
  let γ := min (min η (η*δ/64)) (min (η^3/(4*M)) (η^2*δ/256))
  have g : 0 < γ := by unfold γ; positivity
  have x : 2+4*M ≤ T := le_max_left _ _
  have y : 32 ≤ T*η^2 := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have a₀ : γ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have a₁ : γ*64 ≤ η*δ :=
    (le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_right _ _))
  have a₂ : γ*(4*M) ≤ η^3 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have a₃ : γ*256 ≤ η^2*δ :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨T,γ,θ,by linarith only [x,h],g,e,?_⟩
  intro c n m s H l r
  obtain ⟨R,⟨k,w⟩,j,J,G,v,A,o⟩ := F s H l r
  have z := norm_pos_iff.mpr (s.no_center n)
  let i := n-j-1
  have V := A.prior
  have I : i+1 = n-j := by unfold i;omega
  have q : R ≤ ‖critical n c‖/2 := by
    linarith only [w,mul_le_mul_of_nonneg_right t z.le]
  have U := dist_triangle (critical n c) (critical j c) 0
  have L := dist_triangle (critical j c) (critical n c) 0
  rw [dist_zero_right,dist_zero_right,dist_comm (critical n c)] at U
  rw [dist_zero_right,dist_zero_right] at L
  have K : ‖critical n c‖ ≤ 2*‖critical j c‖ := by linarith only [U,A.interior,q]
  have Z : ‖critical j c‖ ≤ 2*‖critical n c‖ := by linarith only [L,A.interior,q,z]
  have W : ‖critical n c‖*‖dyn c j‖ ≤ M := speed s.exceptional_mem.2 H b J.le Z
  obtain ⟨Q,N⟩ := complement s.exceptional_mem.2 A I p o t k w
  refine ⟨j,J,i,⟨I,V,?_,?_,?_,?_,?_⟩,?_,A.interior.trans_le w,
    R,G,v,A,a₀.trans o,k,w⟩
  · exact Z.trans (mul_le_mul_of_nonneg_right (by linarith only [x,h]) z.le)
  · rw [Rescaling.critical_step]
    linarith only [a₁,floor s.exceptional_mem.2 A p o k (by linarith only [q,z]),
      mul_le_mul_of_nonneg_right K (norm_nonneg (dyn c j))]
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos p)
    linarith only [N,mul_le_mul_of_nonneg_right y z.le]
  · rw [Rescaling.critical_step]
    have L₀ := mul_le_mul_of_nonneg_left (Sweep.carry A I p o).2 z.le
    apply le_of_mul_le_mul_left _ h
    linarith only [L₀,mul_le_mul_of_nonneg_right W (norm_nonneg (dyn c (i+1))),
      mul_le_mul_of_nonneg_right a₂ (show 0 ≤ ‖critical n c‖*‖dyn c n‖ by positivity)]
  · rw [Rescaling.critical_step c n]
    linarith only [Q,mul_le_mul_of_nonneg_right a₃ (norm_nonneg (dyn c (i+1)))]
  rw [Rescaling.critical_step]
  linarith only [x,W,mul_le_mul_of_nonneg_right Z (norm_nonneg (dyn c j))]

end EarlySplit

end
end MandelbrotArea.Periods.Surgery
