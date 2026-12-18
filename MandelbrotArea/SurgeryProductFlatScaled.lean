module

public import MandelbrotArea.SurgeryProductFlatReturn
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
# The flat return is available down to the nearest-root scale
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductFlat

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

public theorem scaled (p : 0 < δ) (a : 0 < A) (b : 1 ≤ B) (u : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {D : ℝ}, c ∈ exceptional → ¬Ample c → 0 < D →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ D → δ ≤ Contacts.gain c n →
        ShortLift.Short c n q A C ∨
          ∃ k : ℕ, 0 < k ∧ q*k ≤ n ∧ ∀ r : ℝ,
            (∃ z ∈ zeros c n, 16*B*(C*(dist z c*‖dyn c n‖)) ≤ r) →
            (∀ i, q*(i+1) ≤ n → 16384*B*r ≤ dist (critical i c) (critical n c)) →
            LocalCubic.Target.Flat c (critical n c) k r B := by
  obtain ⟨C,t,H⟩ := ProductFlat.alternative p a
    (by linarith only [b] : 1 ≤ 16*B) u
  refine ⟨C,t,?_⟩
  intro c D s f d
  filter_upwards [H s f d] with n V
  intro g e
  rcases V g e with U|⟨i,j,l,h,w,x,y,z⟩
  · exact Or.inl U
  refine Or.inr ⟨j-i,Nat.sub_pos_of_lt l,w,?_⟩
  rintro r ⟨z',a',b'⟩ W
  have P : 0 < dist z' c := dist_pos.mpr (by
    rintro rfl
    obtain ⟨i,_,G⟩ := a'
    exact LocalSize.no_zero s.2 i ((critical_eq _ _).trans G))
  have v := norm_pos_iff.mpr (no_short_of_out s.2 n).nonzero
  let T := C*(dist z' c*‖dyn c n‖)
  have Z : 0 < T := mul_pos (one_pos.trans_le t) (mul_pos P v)
  exact flat_at b Z b' le_rfl (x _ a') (y _ a') z l (fun k y' ↦ W k
    ((Nat.mul_le_mul_left q (show k+1 ≤ j-i by omega)).trans w))

end ProductFlat

end
end MandelbrotArea.Periods.Surgery
