module

public import MandelbrotArea.SurgeryYoungerTight
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# At a low derivative time, an absent nearby critical point gives full injectivity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Younger

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}


open Ramified.Landing.FullPull

public lemma inverse_inj (a : 4*R ≤ B)
    (u : Backward.Inverse c (critical m c) c m (‖dyn c m‖*B)) :
    InjOn ((quad c)^[m]) (ball c R) := by
  obtain ⟨g,h,E⟩ := u
  have d := h.slope Charts.center_mem
  rw [E] at d
  change ‖dyn c m‖ * ‖deriv g 0‖ = _ at d
  have o : 0 < ‖dyn c m‖ := pos_of_mul_pos_left (d.symm ▸ h.pos) (norm_nonneg _)
  have q := mul_left_cancel₀ o.ne' d
  have S : ball c R ⊆ g '' disk := by
    apply Subset.trans _ (koebe_quarter h.ana h.inj)
    rw [E,q]
    exact ball_subset_ball (by linarith only [a])
  intro x b y t w
  obtain ⟨r,m,rfl⟩ := S b
  obtain ⟨s,l,rfl⟩ := S t
  rw [h.solves r m,h.solves s l] at w
  exact congrArg g (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h.pos.ne') (add_left_cancel w))

public theorem far (a : 1 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c m R}, c ∉ attracting → Low c A m →
      (∀ z, Earlier c m z → K*R ≤ dist z c) →
      InjOn ((quad c)^[m]) (ball c R) := by
  obtain ⟨η,t,u,v,w⟩ := Gap.fraction a
  let C := 9*(1/η^3)+16
  have y : 0 < C := by unfold C; positivity
  refine ⟨4*C,by positivity,?_⟩
  rintro c (_|m) R s h p
  · exact fun _ _ _ _ e ↦ e
  obtain ⟨i,L,r,_,G,z,H,D,_⟩ := Gap.at_record (no_short_of_out s _) h (Nat.succ_pos _)
    a t u v w
  have l : 4*C*R ≤ C*r^2 := (p z ⟨i,L,H⟩).trans D
  apply inverse_inj _ G
  apply le_of_mul_le_mul_left _ y
  linarith only [l]

end Younger

end
end MandelbrotArea.Periods.Surgery
