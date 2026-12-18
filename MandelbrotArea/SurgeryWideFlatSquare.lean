module

public import MandelbrotArea.SurgeryWideFlatOmitted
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
# Transport small displacements from the critical point scale through the quadratic map
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace WideFlat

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

public lemma square_cover (c : ℂ) (p : 0 < ‖y‖) (a : 0 < α) (e : α ≤ 1) :
    closedBall (quad c y) (α/100000000/32*‖y‖^2) ⊆
      quad c '' closedBall y (α*‖y‖/100000000) := by
  have u : α*‖y‖/100000000 ≤ ‖y‖ := by
    linarith only [mul_le_of_le_one_left p.le e,p]
  have h : AnalyticOnNhd ℂ (quad c) univ := iterate_entire c 1
  apply Subset.trans _ (image_mono ball_subset_closedBall)
  apply Subset.trans _ (koebe_quarter' (h.mono (subset_univ _))
    ((HalfProduct.square c y).mono (ball_subset_ball u)))
  intro z l
  rw [mem_ball,(quad_deriv c y).deriv,norm_mul,Complex.norm_two]
  linarith only [mem_closedBall.mp l,mul_pos a (sq_pos_of_pos p)]

public lemma DiskAt.square (h : DiskAt c y k (α*‖y‖) ε)
    (p : 0 < ‖y‖) (a : 0 < α) (e : α ≤ 1) (o : ε ≤ 1) :
    Extension.Disk c (quad c y) k ‖y‖ (α/100000000/32) (5*ε) := by
  intro w l
  obtain ⟨z,m,rfl⟩ := square_cover c p a e l
  have u := h z m
  have v := mul_le_of_le_one_left p.le e
  have t : ε*(α*‖y‖) ≤ ‖y‖ :=
    (mul_le_of_le_one_left (mul_pos a p).le o).trans v
  have f := dist_triangle z y 0
  rw [dist_zero_right,dist_zero_right] at f
  have g := dist_triangle ((quad c)^[k] z) z 0
  rw [dist_zero_right,dist_zero_right] at g
  have d : ‖(quad c)^[k] z+z‖ ≤ 5*‖y‖ := by
    linarith only [norm_add_le ((quad c)^[k] z) z,g,f,u,t,mem_closedBall.mp m,v,p]
  have n : 0 ≤ ε := nonneg_of_mul_nonneg_left (dist_nonneg.trans u) (mul_pos a p)
  rw [← iterate_succ_apply,iterate_succ_apply',dist_eq_norm,quad,quad,
    add_sub_add_right_eq_sub,sq_sub_sq,norm_mul]
  rw [dist_eq_norm] at u
  linarith only [mul_le_mul d (u.trans (mul_le_mul_of_nonneg_left v n))
    (norm_nonneg _) (by positivity : 0 ≤ 5*‖y‖)]

public theorem no_return (b : 1 ≤ B) (a : 0 < α) (e : α ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c y : ℂ} {m : ℕ},
      InfiniteReturns c → 0 < ‖y‖ → Shield c m ‖y‖ B →
        ¬Return c y (m+1) (α*‖y‖) ε := by
  obtain ⟨θ,o,H⟩ := root_free b (show 0 < α/100000000 by positivity)
    (by linarith only [e])
  refine ⟨min 1 (θ/5),by positivity,?_⟩
  rintro c y m s p v ⟨k,l,d,t⟩
  have h : Shield c k ‖y‖ B := fun z ⟨j,r,x⟩ ↦ v z ⟨j,by omega,x⟩
  have u : dist (quad c y) c = ‖y‖^2 := by
    rw [dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
  exact H s l p h u ((t.square p a e (min_le_left _ _)).mono
    (by linarith only [min_le_right (1:ℝ) (θ/5)]) le_rfl)

end WideFlat

end
end MandelbrotArea.Periods.Surgery
