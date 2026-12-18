module

public import MandelbrotArea.SurgeryHalfProductTighten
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
# One product obstruction in under half of the orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace HalfProduct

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

public theorem obstruction (p : 0 < δ) (a : Span.scaleCost ≤ A) (w : 2 ≤ H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {D : ℝ}, c ∈ exceptional → ¬Ample c → 0 < D →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ D → δ ≤ Contacts.gain c n →
        ∃ i j, 2*(i+j)+1 < n ∧ Short c n i j A H C := by
  obtain ⟨K,k,g⟩ := Rescaling.forced_marked p
  have o := one_pos.trans_le k
  have R := Span.scale_one.trans a
  have r := one_pos.trans_le R
  obtain ⟨T,B,C,M,t,u,l,v,G⟩ := force (travelCost δ) k w r
  have y := one_pos.trans_le t
  have F : Span.scaleCost ≤ fee T K B*A :=
    a.trans (le_mul_of_one_le_left r.le (fee_base T K u))
  refine ⟨(C+2*T+1)*K,one_le_mul_of_one_le_of_one_le (by linarith only [l,t]) k,?_⟩
  intro c D s h b
  filter_upwards [g s h b v] with n Z
  intro x z
  obtain ⟨R,r,D₀,E,P,J,X⟩ := Z x z
  obtain ⟨d,j,V,Y⟩ := G s.2 P J E X
  obtain ⟨m,L,U,W⟩ := latest c n j K B t w
  obtain ⟨i,q,Q,I,N,S⟩ := ResidualProduct.drop s.2 k j V F y w L (Y _ L U)
  obtain ⟨i,q,Q,I,N,S⟩ := tighten s.2 k j V t u w (Span.scale_one.trans a) W Q I N S
  have A' : 0 < C+2*T+1 := by linarith only [l,t]
  have O (y) (g : y ∈ zeros c n) (b : ℕ) :
      (C+2*T+1)*(d*‖dyn c b‖) ≤ (C+2*T+1)*K*(dist y c*‖dyn c b‖) := by
    rw [mul_assoc (C+2*T+1) K,← mul_assoc K]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (V y g) (norm_nonneg _)) A'.le
  refine ⟨i,q,Q,⟨by omega,fun _ g ↦ N.trans (O _ g _),?_⟩,by omega,?_⟩
  · intro y g
    apply lt_of_mul_lt_mul_left _ o.le
    linarith only [S,mul_le_mul_of_nonneg_right (V y g) (norm_nonneg (dyn c n))]
  intro h R u
  have e : Record c h d H T := by
    intro i a' t'
    apply u _ a'
    intro y g
    exact t'.trans ((mul_le_mul_of_nonneg_right
      (by linarith only [l,t] : T ≤ C+2*T+1) (by positivity)).trans (O _ g _))
  have := W h R (Or.inl e)
  omega

public theorem coverage (s : c ∈ exceptional) (p : 0 < δ) (a : Span.scaleCost ≤ A)
    (w : 2 ≤ H) (b : 0 < D)
    (h : ∀ C : ℝ, 1 ≤ C → ∃ᶠ n in atTop,
      ‖dyn c (n+1)‖ ≤ D ∧ δ ≤ Contacts.gain c n ∧
        ∀ i j, 2*(i+j)+1 < n → (∀ m ≤ n, Visits.Low c H m → i+j+m < n) →
          ¬ LocalProduct.Witness c n i j A C) : Ample c := by
  by_contra e
  obtain ⟨C,l,G⟩ := obstruction p a w
  obtain ⟨n,⟨t,g,k⟩,v⟩ := ((h C l).and_eventually (G s e b)).exists
  obtain ⟨i,j,r,Y⟩ := v t g
  exact k _ _ r (fun _ q ↦ Y.low q) Y.witness

end HalfProduct

end
end MandelbrotArea.Periods.Surgery
