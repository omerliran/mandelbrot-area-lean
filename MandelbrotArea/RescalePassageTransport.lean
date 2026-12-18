module

public import MandelbrotArea.RescalePassageTrack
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
# Propagating the entire coherent system of logarithms
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Passage
open Ramified.Landing.FullPull.Gap Growth
open Complex (exp)
variable {C L : ℝ} {S : Set ℂ} {F G : ℂ → ℂ}

@[expose] public def Family (a : ℂ) (R : ℝ) (n : ℕ) (g : ℂ → ℂ) (S : Set ℂ) (x : ℂ) :=
  {F : ℂ → ℂ | Track a R n g F ∧ AnalyticOnNhd ℂ F (ball a R) ∧ F x ∈ S}

public lemma cover (h : Pull a R n g) (u : clear a R (n+1))
    (p : x ∈ ball a R) (q : y ∈ ball a R)
    (s : ChartLogs x (g x) S {z | Earlier x n z}) :
    ChartLogs y (g y) ((fun F ↦ F y) '' Family a R n g S x) {z | Earlier y n z} := by
  rintro z ⟨i,b,e⟩
  have l := b.trans (Nat.lt_succ_self n)
  obtain ⟨Y,v,rfl⟩ := Punctures.extend u q l.le e
  obtain ⟨j,w,E⟩ := s (Y x) ⟨i,b,v.ends x p⟩
  have K := ratio u h b v
  have O : exp j = (Y x-g x)/(Y x-x) := by
    rw [eq_div_iff (sub_ne_zero.mpr (v.ne u l x p))]
    linear_combination -E
  obtain ⟨F,A,d,G⟩ := normalize K p O
  have M (z) (t : z ∈ ball a R) : (1-exp (F z))*(Y z-z) = g z-z := by
    have H := (eq_div_iff (sub_ne_zero.mpr (v.ne u l _ t))).mp (G z t)
    linear_combination -H
  exact ⟨F y,⟨F,⟨Or.inr ⟨i,b,Y,v,M⟩,A,by rwa [d]⟩,rfl⟩,M _ q⟩

public theorem transport (H M : ℝ) (e : 0 < ε) :
    ∃ T δ : ℝ, 1 ≤ T ∧ 0 < δ ∧ ∀ {a x y : ℂ} {R r D : ℝ} {g : ℂ → ℂ}
      {n : ℕ} {S : Set ℂ}, Core a R r D H → Pull a R n g → clear a R (n+1) →
      x ∈ closedBall a r → y ∈ closedBall a r → Coherent S M ε →
      Coherent ((fun F ↦ F y) '' Family a R n g S x) T δ := by
  obtain ⟨T,t,L⟩ := log_bound H M
  obtain ⟨δ,p,J⟩ := transport_close H T e
  refine ⟨T,δ,t,p,?_⟩
  intro a x y R r D g n S v h u b q s
  have V (F) (a' : F ∈ Family a R n g S x) : ∀ z ∈ closedBall a r, ‖F z‖ ≤ T := by
    obtain ⟨k,w,d⟩ := a'
    rcases k with rfl|⟨i,_,Y,_,A⟩
    · exact fun _ _ ↦ by rw [norm_zero];exact zero_le_one.trans t
    exact L v w (fun _ z ↦ off u h (A _ z) z) b (s.bound _ d)
  refine ⟨⟨fun _ ↦ 0,⟨Or.inl rfl,analyticOnNhd_const,s.zero⟩,rfl⟩,?_,?_⟩
  · rintro _ ⟨F,k,rfl⟩
    exact V F k y q
  rintro _ ⟨F,k,rfl⟩ _ ⟨G,j,rfl⟩ Y
  exact J v k.2.1 j.2.1 (split u h k.1 j.1) b q (V _ k) (V _ j)
    (s.close _ k.2.2 _ j.2.2) Y

end Passage

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
