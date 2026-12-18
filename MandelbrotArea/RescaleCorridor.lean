module

public import MandelbrotArea.RescaleEdges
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# Uniform clearance along chains between the two marked points
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Complex (exp)
open Growth.Grid Growth.Grid.Paint
variable {M η : ℝ} {P : ℂ → Prop}

public lemma ends (M : ℝ) :
    ∃ R b : ℝ, M+1 ≤ R ∧ 0 < b ∧ b ≤ 1 ∧
      2*b ≤ Real.exp (-M)/(1+Real.exp M) ∧
      Real.exp (-R) ≤ 1/2 ∧ Real.exp (-R) ≤ Real.exp (-M)/2 ∧
      2*(1+Real.exp M) ≤ Real.exp R ∧ 2*Real.exp (-R) ≤ b := by
  let b := min 1 (Real.exp (-M)/(1+Real.exp M)/2)
  have p : 0 < b := by unfold b; positivity
  have q : b ≤ 1 := min_le_left _ _
  have a : 2*b ≤ Real.exp (-M)/(1+Real.exp M) := by
    linarith only [show b ≤ Real.exp (-M)/(1+Real.exp M)/2 from min_le_right _ _]
  have h := Real.tendsto_exp_atTop
  obtain ⟨R,m,u,t,v⟩ := ((eventually_ge_atTop (M+1)).and
    ((h.eventually_ge_atTop (2/b)).and ((h.eventually_ge_atTop (2/Real.exp (-M))).and
      (h.eventually_ge_atTop (2*(1+Real.exp M)))))).exists
  have e := (div_le_iff₀ p).mp u
  have y := (div_le_iff₀ (Real.exp_pos _)).mp t
  have w : 2*Real.exp (-R) ≤ b := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [e]
  exact ⟨R,b,m,p,q,a,by linarith only [w,q],by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)];linarith only [y],v,w⟩

public theorem corridor (M : ℝ) (v : 0 < ε) :
    ∃ A η : ℝ, 2 ≤ A ∧ 0 < η ∧
      ∀ {S U}, Coherent S M ε → Represents S U →
        ∀ δ : ℝ, 0 < δ → Crossing (accessible U A η) δ 0 1 := by
  obtain ⟨r,p,l,k,t⟩ := separation M v
  obtain ⟨R,b,m,u,y,h,e,j,q,w⟩ := ends M
  let η := min b (r/(1+Real.exp (2*R))^2)
  let A := max 2 (1/r)
  have f : 0 < η := by unfold η; positivity
  have a : 2 ≤ A := le_max_left _ _
  refine ⟨A,η,a,f,?_⟩
  intro S U s z δ d P g C
  by_contra o
  let H := min r (δ*r^2)
  apply traverse (P:=fun x ↦ ¬P (bridgeAt x)) s k (t s) m
    (by unfold H; positivity : 0 < H) (min_le_left _ _)
  · intro x i
    obtain ⟨i₁,i₂⟩ := at_left s l e j i
    have E := Crossing.near s z d a u y h (a:=1) (.inr rfl)
      (show η ≤ _ from min_le_left _ _) (i₂.trans w)
    exact ⟨i₁,fun W ↦ o (E.reverse P W C)⟩
  · intro x i
    obtain ⟨i₁,i₂⟩ := at_right s l q i
    have E := Crossing.near s z d a u y h (a:=0) (.inl rfl)
      (show η ≤ _ from min_le_left _ _) (i₂.trans w)
    exact ⟨i₁,fun L ↦ L (E P g C)⟩
  intro x i x' i' E F G
  have D := same_lane s F G p (E.trans (show H ≤ _ from min_le_right _ _))
  have X := between s z m i p F (show 1/r ≤ A from le_max_right _ _)
    (show η ≤ _ from min_le_right _ _)
  have Y := between s z m i' p G (show 1/r ≤ A from le_max_right _ _)
    (show η ≤ _ from min_le_right _ _)
  exact not_congr ⟨C _ X _ Y D,C _ Y _ X ((dist_comm _ _).trans_le D)⟩

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
