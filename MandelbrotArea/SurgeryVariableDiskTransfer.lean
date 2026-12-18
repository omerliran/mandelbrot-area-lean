module

public import MandelbrotArea.SurgeryVariableDiskUnique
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
# A close encounter remains close throughout a connected pullback
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace VariableDisk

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
open Cascade
open Gap.RigidReturn.Sweep

public lemma transfer (h : Wide c q (L^2)) (p : 0 < L) (l : i < q)
    (e : Attached c x z q L (1/1024))
    (a : dist (critical i c) x ≤ L^2/4096) (u : Close c z q i (L^2)) :
    Close c x q i (L^2) := by
  have d := sq_pos_of_pos p
  have b := slope_pos h d l.le
  obtain ⟨U,t,m,n,V⟩ := e
  by_contra! D
  unfold Close at D
  have C : ContinuousOn (fun z ↦ dist ((quad c)^[q-i] z) c*‖dyn c i‖) U := by
    simp only [dist_eq_norm]
    exact ((((iterate_entire c (q-i)).mono (subset_univ U)).continuousOn).sub
      continuousOn_const).norm.mul continuousOn_const
  obtain ⟨w,r,E⟩ := t.intermediate_value n m C
    (show L^2/128 ∈ Icc _ _ from ⟨u,(not_le.mp D).le⟩)
  change dist ((quad c)^[q-i] w) c*‖dyn c i‖ = L^2/128 at E
  let R := L^2/128/‖dyn c i‖
  have o : R < rAt c i (L^2) := by
    unfold R rAt
    field_simp
    linarith only [d]
  have T : dist ((quad c)^[q-i] w) c = R := (eq_div_iff b.ne').mpr E
  have Z : R*‖dyn c i‖ = L^2/128 := div_mul_cancel₀ _ b.ne'
  have H : dist ((quad c)^[q] w) (critical i c) < R*‖dyn c i‖/4 := by
    linarith only [V w r,a,d,Z,dist_triangle_right ((quad c)^[q] w) (critical i c) x]
  have B : (quad c)^[q] w ∈ ball ((quad c)^[i] c) (R*‖deriv ((quad c)^[i]) c‖/4) := by
    rw [mem_ball,← critical_eq,(state c c i).2.deriv]
    exact H
  have J := inj h d l.le
  obtain ⟨v,G,F⟩ := koebe_quarter' ((iterate_entire c i).mono (subset_univ _))
    (J.mono (ball_subset_ball o.le)) B
  have f := J (ball_subset_ball o.le G) (mem_ball.mpr (T.trans_lt o))
    (F.trans (by rw [← iterate_add_apply,Nat.add_sub_of_le l.le]))
  exact (mem_ball.mp G).ne (f ▸ T)

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
