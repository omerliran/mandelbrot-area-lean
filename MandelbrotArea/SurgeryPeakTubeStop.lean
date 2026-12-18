module

public import MandelbrotArea.SurgeryPeakTubeMove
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
# A large physical peak in the marked configuration of an actual gain
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace PeakTube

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
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open Gap.PhaseTube Rescaling.Span RootRing
open MandelbrotArea.Univalent MandelbrotArea.Univalent.Punctured
open InitialTube
variable {U₀ : ℕ → ℂ → ℂ} {L₀ : ℝ}

public theorem stop (p : 0 < δ) :
    ∃ K T η : ℝ, 1 ≤ K ∧ 1 ≤ T ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ {c : ℂ} {A B L : ℝ}, c ∈ exceptional → ¬Ample c → 0 < A →
      100000 ≤ B → 2*(K+1)+1 ≤ (2*B^2)^2 →
        ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ Contacts.gain c n →
          ∃ w i j k d, Stop c w n i j k d B K (travelCost δ) T η L := by
  obtain ⟨K,t,G⟩ := forced_marked p
  obtain ⟨T,η,u,q,r,F⟩ := contact_path (travelCost δ)
  refine ⟨K,T+1,η/2,t,by linarith only [u],half_pos q,by linarith only [r],?_⟩
  intro c A B L s f a b h
  let M := max K (max (16/η) (8*L))
  have w : K ≤ M := le_max_left _ _
  have y : 16 ≤ M*η := (div_le_iff₀ q).mp
    ((le_max_left _ _).trans (le_max_right _ _))
  have l : 8*L ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have v := one_pos.trans_le (t.trans w)
  have j := one_pos.trans_le (rootCost_one (lengthScale_large b))
  filter_upwards [G s f a (mul_pos v j)] with n Q
  intro n₀ n₁
  obtain ⟨R,r',D,g,o,H,d,J,x,z,m₀,d₀,J₀,X,x₀,E,_,z₀,e,L'⟩ := Q n₀ n₁
  have P := X x ⟨n,le_rfl,x₀⟩
  have V := d₀.trans_le P
  have Y : ∀ z ∈ zeros c n, dist x c ≤ K*dist z c :=
    fun z i ↦ E.trans (mul_le_mul_of_nonneg_left (X z i) (zero_le_one.trans t))
  have Z : M*rootCost (lengthScale B)*dist z x < dist x c := by
    apply lt_of_le_of_lt _ (L'.trans_le P)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (mul_pos v j).le J₀) dist_nonneg
  obtain ⟨w',i,j,k,U⟩ := move b h q r (t.trans w) w y l s g H o m₀ z₀ e V Y
    (F o H g m₀ (dist_pos.mp V)) Z x₀
  exact ⟨w',i,j,k,dist x c,U⟩

end PeakTube

end
end MandelbrotArea.Periods.Surgery
