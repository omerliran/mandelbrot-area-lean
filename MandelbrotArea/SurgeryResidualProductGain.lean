module

public import MandelbrotArea.SurgeryResidualProductShort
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
# A product obstruction restricted to the first half and the last record gap
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ResidualProduct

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

public theorem obstruction (p : 0 < δ) (a : Span.scaleCost ≤ A) (w : 2 ≤ H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {B : ℝ}, c ∈ exceptional → ¬Ample c → 0 < B →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ B → δ ≤ Contacts.gain c n →
        ∃ i j, Short c n i j A H C := by
  obtain ⟨K,k,g⟩ := Rescaling.forced_marked p
  have o := one_pos.trans_le k
  have r := one_pos.trans_le (Span.scale_one.trans a)
  have σ : 0 < 1/(A*K) := by positivity
  obtain ⟨T,C,M,l,v,b,G⟩ := force (travelCost δ) k
    (show 0 < H by linarith only [w]) σ
  refine ⟨(C+2*T)*K,one_le_mul_of_one_le_of_one_le (by linarith only [l,v]) k,?_⟩
  intro c B s u b'
  filter_upwards [g s u b' b] with n U
  intro y z
  obtain ⟨R,r,D,e,q,t,X⟩ := U y z
  obtain ⟨d,j,F,f⟩ := G s.2 q t e X
  exact short s.2 k j F a l v w f

public theorem coverage (s : c ∈ exceptional) (p : 0 < δ) (a : Span.scaleCost ≤ A)
    (w : 2 ≤ H) (b : 0 < B)
    (h : ∀ C : ℝ, 1 ≤ C → ∃ᶠ n in atTop,
      ‖dyn c (n+1)‖ ≤ B ∧ δ ≤ Contacts.gain c n ∧
        ∀ i j, 2*i+j < n → (∀ m ≤ n, Visits.Low c H m → i+j+m < n) →
          ¬ LocalProduct.Witness c n i j A C) : Ample c := by
  by_contra e
  obtain ⟨C,l,G⟩ := obstruction p a w
  obtain ⟨n,⟨t,g,k⟩,v⟩ := ((h C l).and_eventually (G s e b)).exists
  obtain ⟨i,j,Y⟩ := v t g
  exact k _ _ Y.early (fun _ q ↦ Y.low q) Y.witness

end ResidualProduct

end
end MandelbrotArea.Periods.Surgery
