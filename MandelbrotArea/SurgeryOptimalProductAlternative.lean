module

public import MandelbrotArea.SurgeryOptimalProductProtection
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
# A first-fraction second index unless there is an exceptionally small later return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OptimalProduct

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

public theorem alternative (p : 0 < δ) (a : Span.scaleCost ≤ A) (w : 2 ≤ H)
    (t : 1 ≤ T) (b : 0 < B) (q : ℕ) (u : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B → δ ≤ Contacts.gain c n →
        ∃ i j, 2*(i+j)+1 < n ∧ Short c n i j A H C ∧
          (q*(j+1) ≤ n+1 ∨
            (i < j ∧ (∀ k ≤ i, T*‖critical j c‖ < ‖critical k c‖) ∧
              ∀ y ∈ zeros c i, ‖critical j c‖^2 ≤ 160000*dist y c)) := by
  obtain ⟨F,f,g⟩ := retreat p
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 160000) (one_le_pow₀ (n:=2) t)) q u
  let M := max (A*(F*T)^2) (2*B*Span.scaleCost)
  have k := one_pos.trans_le (Span.scale_one.trans a)
  have l : A*(F*T)^2 ≤ M := le_max_left _ _
  have m : A ≤ M := (le_mul_of_one_le_right k.le
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le f t))).trans l
  obtain ⟨C,y,G⟩ := obstruction p (a.trans m) w
  refine ⟨C,y,?_⟩
  intro c s d
  filter_upwards [G s d b,g s.2 d,relative (B:=B) s d p y one_pos] with n V Y R
  intro Z x
  obtain ⟨i,j,e,I,L⟩ := V Z x
  have L' := one_le_mul_of_one_le_of_one_le y ((Span.scale_one.trans a).trans m)
  have r := R Z x I.witness
  rw [one_mul] at r
  have D := weak s.2 I.witness r.le Z (le_max_right _ _)
  by_cases h : ∃ h ≤ i, h ≤ j ∧ ‖critical h c‖ ≤ T*‖critical j c‖
  · obtain ⟨h,s₀,s₁,U⟩ := h
    obtain ⟨z,E,z',Q⟩ := Y x h (by omega) (protect s.2 L L' s₀ s₁ D U)
    have A' : ‖critical z c‖ ≤ F*T*‖critical j c‖ :=
      Q.trans ((mul_le_mul_of_nonneg_left U (zero_le_one.trans f)).trans_eq (mul_assoc _ _ _).symm)
    exact ⟨i,z,by omega,replace I (E.trans s₁) k A' l,Or.inl z'⟩
  have j' : i < j := lt_of_not_ge fun q ↦
    h ⟨j,q,le_rfl,le_mul_of_one_le_left (norm_nonneg _) t⟩
  push Not at h
  have Q : Short c n i j A H C := replace I le_rfl k
    (show ‖critical j c‖ ≤ 1*‖critical j c‖ by rw [one_mul]) (by simpa using m)
  exact ⟨i,j,e,Q,Or.inr ⟨j',fun k u ↦ h k u (u.trans j'.le),L.inclusive s.2 L' j'.le D⟩⟩

end OptimalProduct

end
end MandelbrotArea.Periods.Surgery
