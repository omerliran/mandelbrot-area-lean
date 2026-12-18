module

public import MandelbrotArea.PeriodicWindow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Summability near a point outside the closed critical orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm Renorm.Julia Renorm.Expansion Renorm.Envelope
variable {x y u : ℂ} {R r δ a₀ b t B : ℝ} {S T U V : Set ℂ}

open scoped Classical

@[expose] public def localMass (c : ℂ) (S : Set ℂ) (n : ℕ) :=
  ∑ z ∈ (fixed c n).filter (· ∈ S), (‖mulAt c z n‖⁻¹)^2

public lemma local_nn (c : ℂ) (S : Set ℂ) (n : ℕ) : 0 ≤ localMass c S n :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

public lemma band_bound (H : Band c a₀ b) (q : 0 < R) (p : 0 < δ) (l : δ ≤ 1/128)
    (t : ∀ x ∈ ball u (R*δ), value c x ∈ Ioo a₀ b)
    (d : ∀ z ∈ S, misses c z R ∧ dist u z ≤ R/128)
    (k : 0 < m) (w : ∀ z ∈ fixed c m, z ∈ S → 4 < ‖mulAt c z m‖) :
    localMass c S m * ((δ*R/64)^2 * π) ≤ volume.real (layerAt c a₀ b m) := by
  let I := (fixed c m).filter (· ∈ S)
  let D := raySize c m R
  have x (z) (h : z ∈ I) : (quad c)^[m] z = z ∧ 4 < ‖mulAt c z m‖ ∧
      misses c z R ∧ dist u z ≤ R/128 := by
    obtain ⟨v,f⟩ := Finset.mem_filter.mp h
    exact ⟨(fixed_iff k).mp v,w z v f,d z f⟩
  have g (z) (t' : z ∈ I) : ∃ w, ball w (δ*D z/64) ⊆
      ball z (D z/16) ∩ layerAt c a₀ b m :=
    band_window (x z t').2.2.1 (x z t').1 q (x z t').2.2.2 p l t
  choose! y v using g
  let F z := ball (y z) (δ*D z/64)
  have o : (I : Set ℂ).PairwiseDisjoint F := by
    intro z hz a ha h
    obtain ⟨e,f,j,_⟩ := x z hz
    obtain ⟨e',f',j',_⟩ := x a ha
    have b₁ : D z / 4 ≤ dist a z := fixed_apart q j e e' f h.symm
    have b₂ : D a / 4 ≤ dist z a := fixed_apart q j' e' e f' h
    apply Set.disjoint_left.mpr
    intro u t₁ t₂
    have d₁ := mem_ball.mp (v z hz t₁).1
    have d₂ := mem_ball.mp (v a ha t₂).1
    rw [dist_comm a z] at b₁
    rw [dist_comm u z] at d₁
    linarith only [b₁,b₂,d₁,d₂,dist_triangle z u a,dist_nonneg (x:=z) (y:=a)]
  have a : (⋃ z ∈ I, F z) ⊆ layerAt c a₀ b m :=
    iUnion₂_subset fun z h ↦ (v _ h).trans inter_subset_right
  have j := measureReal_mono a (H.finite m)
  rw [measureReal_biUnion_finset o (fun _ _ ↦ measurableSet_ball)
    (fun _ _ ↦ measure_ball_lt_top.ne)] at j
  rw [localMass, Finset.sum_mul]
  refine le_trans (le_of_eq (Finset.sum_congr (show _ = I from rfl) ?_)) j
  intro z _
  unfold F D raySize
  rw [Univalent.Cut.ball_area _ (by positivity)]
  ring

end
end MandelbrotArea.Periods.Susceptibility
