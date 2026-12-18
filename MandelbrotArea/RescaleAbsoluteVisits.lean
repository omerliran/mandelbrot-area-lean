module

public import MandelbrotArea.RescaleFirstLoss
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Uniform choices before fixing a radius for the visits
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve
open Ramified.Landing.FullPull
open Gap
namespace VisitsAtScale
variable {η ι σ α β γ D H M r₀ κ τ : ℝ}

open MandelbrotArea.Univalent

/-- Uniform choice of the chart parameters at every absolute radius.
All smaller visits before the chosen index have a lower derivative bound. -/
public theorem absolute :
    ∃ η κ : ℝ, 0 < η ∧ η < 1 ∧ 0 < κ ∧ κ < 1 ∧
      ∀ c : ℂ, InfiniteReturns c → ∀ R : ℝ, 0 < R →
      ∃ k n B τ, (τ = η ∨ τ = κ) ∧ 3*B ≤ R ∧ Guided c n k B τ ∧ Protected c k R := by
  obtain ⟨_,η,_,p,r,H⟩ := guided_samples
  let κ : ℝ := 1/32768
  have t : 0 < κ := by unfold κ; norm_num
  have u : 32768*κ ≤ 1 := by unfold κ; norm_num
  refine ⟨η,κ,p,r,t,by linarith only [u],?_⟩
  intro c s R q
  obtain ⟨k,z,n,L,_,h⟩ := (H c s (R/3) (by positivity)).exists
  have l := h.earlier k le_rfl
  obtain ⟨_,_,m,_,B,_,τ,a,g,w,j⟩ := selected h (no_short s n) q
    (by linarith only [l,z,q]) t u
  rcases j with rfl|j
  · by_cases e : 3*B ≤ R
    · exact ⟨m,_,_,_,a,e,g,w⟩
    exact ⟨m,_,_,η,.inl rfl,by linarith only [l,z],h,w⟩
  exact ⟨m,_,_,_,a,j,g,w⟩

/-- The disk size is allowed to vary with the prescribed time cutoff. -/
public lemma after_cutoff (p : 0 < η) (u : η < 1) (q : 0 < κ) (v : κ < 1)
    (s : InfiniteReturns c) (N : ℕ) (t : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ R < δ ∧ ∀ {n k : ℕ} {B τ : ℝ}, (τ = η ∨ τ = κ) →
      B ≤ R → Guided c n k B τ → N < k ∧ ‖critical k c‖ < δ := by
  obtain ⟨i,_,e⟩ := (Finset.range (N+1)).exists_min_image (fun i ↦ ‖critical i c‖)
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have g := norm_pos_iff.mpr (s.no_center i)
  let C := max (stretch (1-η)) (stretch (1-κ))
  have A : 1 ≤ C := (stretch_one p u).trans (le_max_left _ _)
  have D := one_pos.trans_le A
  obtain ⟨R,b,l⟩ := exists_between (div_pos (lt_min t g) D)
  have W := (lt_div_iff₀' D).mp l
  obtain ⟨d,y⟩ := lt_min_iff.mp W
  refine ⟨R,b,(le_mul_of_one_le_left b.le A).trans_lt d,?_⟩
  intro n k B τ a r h
  have J : stretch (1-τ) ≤ C := by
    rcases a with rfl|rfl
    · exact le_max_left _ _
    exact le_max_right _ _
  have V := h.size.trans (mul_le_mul J r h.pos.le D.le)
  exact ⟨lt_of_not_ge (fun m ↦ y.not_ge ((e k (Finset.mem_range.mpr (by omega))).trans V)),
    V.trans_lt d⟩

/-- The same chart works simultaneously at every relative scale
fitting inside the chosen disk. The count grows at most quartically. -/
public lemma protected_count (s : InfiniteReturns c) (g : Guided c n k B τ)
    (w : Protected c k R) (t : 0 < T) (j : T*B ≤ R) {I : Finset ℕ}
    (m : ∀ i ∈ I, i < k ∧ ‖critical i c‖ ≤ T*B) :
    (I.card : ℝ) ≤ visitsBound τ 1 * T^4 := by
  have v : (I.card : ℝ) ≤ visitsBound τ T :=
    g.count s t (fun i x ↦ (m i x).1) (fun i x ↦ (m i x).2)
      (fun i x ↦ w i (m i x).1 ((m i x).2.trans j))
  exact v.trans_eq (by unfold visitsBound; ring)

public theorem simultaneous :
    ∃ η κ M : ℝ, 0 < η ∧ 0 < κ ∧ ∀ c : ℂ, InfiniteReturns c →
      ∀ δ : ℝ, 0 < δ → ∃ᶠ k : ℕ in atTop, ‖critical k c‖ < δ ∧
        ∃ n B τ R, (τ = η ∨ τ = κ) ∧ 3*B ≤ R ∧ R < δ ∧
          Guided c n k B τ ∧ Protected c k R ∧
          ∀ T : ℝ, 0 < T → T*B ≤ R → ∀ I : Finset ℕ,
          (∀ i ∈ I, i < k ∧ ‖critical i c‖ ≤ T*B) → (I.card : ℝ) ≤ M*T^4 := by
  obtain ⟨η,κ,p,u,q,v,F⟩ := absolute
  refine ⟨η,κ,max (visitsBound η 1) (visitsBound κ 1),p,q,?_⟩
  intro c s δ t
  rw [frequently_atTop]
  intro N
  obtain ⟨R,r,b,h⟩ := after_cutoff p u q v s N t
  obtain ⟨k,n,B,τ,a,j,g,w⟩ := F c s R r
  obtain ⟨l,d⟩ := h a (by linarith only [j,g.pos]) g
  refine ⟨k,l.le,d,n,B,τ,R,a,j,b,g,w,?_⟩
  intro T e y I m
  apply (protected_count s g w e y m).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases a with rfl|rfl
  · exact le_max_left _ _
  exact le_max_right _ _

end VisitsAtScale

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
