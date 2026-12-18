module

public import MandelbrotArea.SurgeryEarlySplitGap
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
# A well-inside obstruction with a strong first derivative at an arbitrarily small target radius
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

public theorem encounter (b : 1 ≤ B) (d : 0 < δ) (t : δ ≤ 1/4) :
    ∃ η θ : ℝ, 0 < η ∧ 0 < θ ∧ ∀ {c : ℂ} {n m : ℕ},
      InfiniteReturns c → Shield c m ‖critical n c‖ B → m ≤ n →
      ((n:ℝ)+1)^3*‖dyn c (n+1)‖ ≤ θ*((m:ℝ)+1)^3 →
      ∃ R ∈ Icc (δ*‖critical n c‖) (2*δ*‖critical n c‖),
        ∃ j < m, ∃ g v, Hit c n j R g v ∧ η ≤ 1-‖v‖ := by
  obtain ⟨η,u,G⟩ := hole b d t
  obtain ⟨θ,e,F⟩ := Sweep.Branches.Power.Flat.local_floor b d
  refine ⟨η,θ,u,e,?_⟩
  intro c n m s h l y
  obtain ⟨R,w,K⟩ := G s (norm_pos_iff.mpr (s.no_center n)) h rfl
  have r := (mul_pos d (norm_pos_iff.mpr (s.no_center n))).trans_le w.1
  obtain ⟨j,p,g,v,a⟩ := ContactsAtScale.first r l (fun A ↦ y.not_gt (F s h w.1 l A))
  have z := K j p
  rw [abs_of_neg (sub_neg.mpr a.interior),a.radius] at z
  exact ⟨R,w,j,p,g,v,a,le_of_mul_le_mul_right (by linarith only [z]) r⟩

public lemma floor (s : c ∉ attracting) (a : Hit c n j R g v)
    (p : 0 < η) (b : η ≤ 1-‖v‖)
    (w : δ*‖critical n c‖ ≤ R) (u : R ≤ ‖critical n c‖) :
    η*δ ≤ 64*‖critical n c‖*‖dyn c j‖ := by
  have v := a.chart.pos
  have q := v.trans_le u
  apply le_of_mul_le_mul_left _ q
  have W := pow_le_pow_left₀ (by positivity)
    (show ‖critical n c‖+R ≤ 2*‖critical n c‖ by linarith only [u]) 2
  linarith only [Sweep.Branches.floor s a b,mul_le_mul_of_nonneg_left w p.le,
    mul_le_mul_of_nonneg_right W (norm_nonneg (dyn c j))]

end EarlySplit

end
end MandelbrotArea.Periods.Surgery
