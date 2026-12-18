module

public import MandelbrotArea.SurgeryVariableDiskData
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
# The smaller disk at each depth cannot return too near the critical value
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

public lemma omitted (h : Wide c q d) (e : 0 < d) (a : i ≤ q) (p : 0 < j)
    (l : j ≤ i) : rAt c i d*‖dyn c j‖/4 ≤ dist (critical j c) c := by
  by_contra! u
  have w : c ∈ ball ((quad c)^[j] c) (rAt c i d*‖deriv ((quad c)^[j]) c‖/4) := by
    rw [mem_ball,dist_comm,(state c c j).2.deriv,← critical_eq]
    exact u
  obtain ⟨y,t,F⟩ := koebe_quarter' ((iterate_entire c j).mono (subset_univ _))
    (prior h e a l) w
  rw [← Nat.sub_add_cancel p,iterate_succ_apply',quad] at F
  have Z := add_right_cancel (F.trans (zero_add c).symm)
  exact free h e a (by omega : j-1 < i) t (eq_zero_of_pow_eq_zero Z)

public lemma escape (h : Wide c q d) (e : 0 < d) (a : i ≤ q) (p : 0 < j)
    (l : j ≤ i) (u : dist x c*‖dyn c i‖ ≤ d/128) :
    dist (critical j c) c ≤ 2*dist ((quad c)^[j] x) c := by
  have b := slope_pos h e a
  have D : 32*dist x c ≤ rAt c i d := by
    rw [rAt,le_div_iff₀ (by positivity)]
    linarith only [u]
  have X : 8*dist x c < rAt c i d := by
    rw [rAt,lt_div_iff₀ (by positivity)]
    linarith only [u,e]
  have G := (physical_growth ((iterate_entire c j).mono (subset_univ _)) (prior h e a l) X).1
  rw [(state c c j).2.deriv,← critical_eq] at G
  change _ ≤ 2*dist x c*‖dyn c j‖ at G
  linarith only [G,dist_triangle_left (critical j c) c ((quad c)^[j] x),
    mul_le_mul_of_nonneg_right D (norm_nonneg (dyn c j)),omitted h e a p l,
    dist_nonneg (x:=critical j c) (y:=c)]

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
