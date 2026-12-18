module

public import MandelbrotArea.RimReturnWalk
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Uniform estimates at a point for holomorphic maps into the disk
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Shape

variable {U V W H P Q : Set ℂ}

open scoped ComplexConjugate

public lemma quarter (a : ‖x‖ < 1) (b : ‖y‖ < 1)
    (h : ‖mobius x y‖ ≤ 1/4) : ‖y‖ ≤ (‖x‖+2)/3 := by
  rw [mobius_def,norm_div,div_le_iff₀ (norm_mobius_denom_pos a b)] at h
  have e : ‖1-conj x * x‖ = 1-‖x‖^2 := by
    rw [Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_of_nonneg (by nlinarith [norm_nonneg x])]
  have q := norm_add_le (1-conj x*x) (conj x*(x-y))
  rw [show 1-conj x*x+conj x*(x-y) = 1-conj x*y by ring,e,norm_mul,
    RCLike.norm_conj] at q
  have g := norm_sub_norm_le y x
  rw [norm_sub_rev] at g
  linarith only [h,q,g,sq_nonneg (1-‖x‖),mul_le_of_le_one_left (norm_nonneg (x-y)) a.le]

public lemma compare (p : 0 < R) (a : AnalyticOnNhd ℂ g (ball x R))
    (b : MapsTo g (ball x R) disk) (h : dist y x < R/4) :
    ‖g y‖ ≤ (‖g x‖+2)/3 := by
  have u := mem_ball_zero_iff.mp (b (mem_ball_self p))
  let φ := fun w : ℂ ↦ x+(R:ℂ)*w
  have m : MapsTo φ disk (ball x R) := by
    intro z d
    rw [mem_ball,dist_eq_norm,show φ z - x = (R:ℂ)*z by unfold φ;ring,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg p.le]
    exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp d)
  have v := b.comp m
  have f : Pointed (mobius (g x) ∘ g ∘ φ) := by
    refine ⟨?_,(mapsTo_mobius u).comp v,by simp [φ]⟩
    intro z d
    have t : AnalyticAt ℂ φ z := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    exact (mob_ana u _ (v d)).comp (f:=g ∘ φ) ((a _ (m d)).comp t)
  let z := (y-x)/(R:ℂ)
  have k : ‖z‖ < 1/4 := by
    unfold z
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_lt_iff₀ p,← dist_eq_norm]
    linarith only [h]
  have o : z ∈ disk := mem_ball_zero_iff.mpr (by linarith only [k])
  have s : φ z = y := by
    unfold φ z
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),add_sub_cancel]
  have j := f.shrink o
  rw [comp_apply,comp_apply,s] at j
  exact quarter u (mem_ball_zero_iff.mp (b (s ▸ m o))) (j.trans k.le)

@[expose] public def bounded (U : Set ℂ) :=
  {z ∈ U | ∃ r : ℝ, r < 1 ∧ ∀ {g : ℂ → ℂ}, AnalyticOnNhd ℂ g U →
    MapsTo g U disk → g 0 = 0 → ‖g z‖ ≤ r}

public lemma shift (p : 0 < R) (h : ball x R ⊆ U)
    (m : x ∈ bounded U) (t : dist y x < R/4) : y ∈ bounded U := by
  obtain ⟨_,r,j,v⟩ := m
  refine ⟨h (mem_ball.mpr (by linarith only [p,t])),(r+2)/3,by linarith only [j],?_⟩
  intro g a b z
  exact (compare p (a.mono h) (b.mono_left h) t).trans (by linarith only [v a b z])

public lemma open_bounded (a : IsOpen U) : IsOpen (bounded U) := by
  apply Metric.isOpen_iff.mpr
  intro x h
  obtain ⟨R,p,k⟩ := Metric.isOpen_iff.mp a _ h.1
  exact ⟨R/4,by positivity,fun y t ↦ shift p k h (mem_ball.mp t)⟩

public lemma open_unbounded (a : IsOpen U) : IsOpen (U \ bounded U) := by
  apply Metric.isOpen_iff.mpr
  rintro x ⟨h,q⟩
  obtain ⟨R,p,k⟩ := Metric.isOpen_iff.mp a _ h
  refine ⟨R/8,by positivity,?_⟩
  intro y l
  rw [mem_ball,dist_comm] at l
  have j : ball y (R/2) ⊆ ball x R :=
    ball_subset_ball' (by rw [dist_comm];linarith only [p,l])
  exact ⟨k (j (mem_ball_self (half_pos p))),
    fun m ↦ q (shift (half_pos p) (j.trans k) m (by linarith only [l]))⟩

public theorem access (a : IsOpen U) (p : IsPreconnected U)
    (b : 0 ∈ U) : U ⊆ bounded U := by
  have v : 0 ∈ bounded U :=
    ⟨b,0,zero_lt_one,fun _ _ q ↦ by rw [q,norm_zero]⟩
  apply p.subset_left_of_subset_union (open_bounded a) (open_unbounded a)
    disjoint_sdiff_right _ ⟨0,b,v⟩
  intro x h
  by_cases k : x ∈ bounded U
  · exact Or.inl k
  exact Or.inr ⟨h,k⟩

end Shape

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
