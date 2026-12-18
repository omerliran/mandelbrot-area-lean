module

public import MandelbrotArea.SurgeryVariableDiskExclude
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
# Common input radii inside a dyadic derivative interval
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

public lemma radius (h : Wide c q d) (e : 0 < d) (i₀ : i ≤ q)
    (r : 0 < R) (a : R*A = d/8192) (b : ‖dyn c i‖ ≤ 2*A) :
    512*R < rAt c i d := by
  have p := slope_pos h e i₀
  rw [rAt,lt_div_iff₀ (by positivity)]
  linarith only [a,mul_le_mul_of_nonneg_left b r.le,e]

public lemma profile (h : Wide c q d) (e : 0 < d) (i₀ : i ≤ q)
    (r : 0 < R) (a : R*A = d/8192) (b : ‖dyn c i‖ ≤ 2*A)
    (s : 1 ≤ T) (v : dist (critical i c) c ≤ T*d) (l : z ∈ closedBall c (64*R)) :
    dist ((quad c)^[i] z) c ≤ 2*(T*d) := by
  have X := mem_closedBall.mp l
  have G := (physical_growth ((iterate_entire c i).mono (subset_univ _))
    (inj h e i₀) (z:=z) (by linarith only [X,radius h e i₀ r a b])).1
  rw [(state c c i).2.deriv,← critical_eq] at G
  change _ ≤ 2*dist z c*‖dyn c i‖ at G
  linarith only [G,v,dist_triangle ((quad c)^[i] z) (critical i c) c,
    mul_le_mul_of_nonneg_right X (norm_nonneg (dyn c i)),a,
    mul_le_mul_of_nonneg_left b r.le,mul_le_mul_of_nonneg_right s e.le,e]

public theorem separate (t : 0 < T) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {q i j : ℕ} {L R A : ℝ},
      0 < L → Wide c q (L^2) → i < j → j ≤ q →
      0 < R → R*A = L^2/8192 → A ≤ ‖dyn c i‖ → ‖dyn c i‖ ≤ 2*A →
      dist (critical i c) c ≤ T*L^2 →
        ¬ (∀ z ∈ closedBall c (2*R), dist ((quad c)^[i] z) ((quad c)^[j] z) ≤ θ*L^2) := by
  obtain ⟨θ,p,F⟩ := no_disk t (by norm_num : (0:ℝ)<1/65536)
  refine ⟨θ,p,?_⟩
  intro c q i j L R A o h J K r a l b X W
  have d := sq_pos_of_pos o
  have V : Wide c (j-i) (L^2) := fun m n v ↦ h m n (by omega)
  apply F o V (Nat.sub_pos_of_lt J) X
  intro y u
  have G : y ∈ ball ((quad c)^[i] c) (R*‖deriv ((quad c)^[i]) c‖/4) := by
    rw [mem_ball,← critical_eq,(state c c i).2.deriv]
    change _ < R*‖dyn c i‖/4
    linarith only [mem_closedBall.mp u,mul_le_mul_of_nonneg_left l r.le,a,d]
  have H := radius h d (J.le.trans K) r a b
  obtain ⟨z,m,rfl⟩ := koebe_quarter' ((iterate_entire c i).mono (subset_univ _))
    ((inj h d (J.le.trans K)).mono (ball_subset_ball (by linarith only [r,H]))) G
  rw [← iterate_add_apply,Nat.sub_add_cancel J.le,dist_comm]
  exact W z (mem_closedBall.mpr (by linarith only [mem_ball.mp m,r]))

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
