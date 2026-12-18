module

public import MandelbrotArea.SurgeryVariableDiskCount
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
# Uniform inverse derivative mass at the common target radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace VariableDisk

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
open Cascade
open Gap.RigidReturn.Sweep

public theorem mass_from (s : 1 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {q : ℕ} {d D : ℝ} {I : Finset ℕ},
      0 < d → Wide c q d → 0 < D →
      (∀ i ∈ I, i ≤ q ∧ dist (critical i c) c ≤ T*d ∧ D ≤ ‖dyn c i‖) →
      (∑ i ∈ I, ‖dyn c i‖⁻¹) ≤ C/D := by
  obtain ⟨M,K⟩ := count s
  refine ⟨2*((M:ℝ)+1),by positivity,?_⟩
  intro c q d D I e h p X
  induction I using Finset.strongInductionOn generalizing D with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|a
    · rw [Finset.sum_empty]
      positivity
    obtain ⟨k,z,w⟩ := I.exists_min_image (fun i ↦ ‖dyn c i‖) a
    let L := ‖dyn c k‖
    have v : D ≤ L := (X k z).2.2
    have l := p.trans_le v
    let f := fun i ↦ ‖dyn c i‖ ≤ 2*L
    let J := I.filter f
    let V := I.filter (fun i ↦ ¬f i)
    have u : V ⊂ I := by
      refine ⟨Finset.filter_subset _ _,?_⟩
      intro a
      have y : ¬ f k := (Finset.mem_filter.mp (a z)).2
      exact y (show L ≤ 2*L by linarith only [l])
    have Y := ih V u (D:=2*L) (by positivity) (fun i a ↦ ⟨(X i (u.1 a)).1,
      (X i (u.1 a)).2.1,le_of_not_ge (Finset.mem_filter.mp a).2⟩)
    have U : (J.card:ℝ) ≤ (M:ℝ) := by
      apply Nat.cast_le.mpr
      refine K e h l ?_
      intro i t
      obtain ⟨x,y⟩ := Finset.mem_filter.mp t
      exact ⟨(X i x).1,(X i x).2.1,w i x,y⟩
    have Z : (∑ i ∈ J, ‖dyn c i‖⁻¹) ≤ (M:ℝ)/L := by
      rw [div_eq_mul_inv]
      apply le_trans _ (mul_le_mul_of_nonneg_right U (inv_nonneg.mpr l.le))
      simpa only [Finset.sum_const,nsmul_eq_mul,one_div] using
        (Finset.sum_le_sum (s:=J) (fun i a ↦
          one_div_le_one_div_of_le l (w i (Finset.mem_filter.mp a).1)) :
          (∑ i ∈ J, 1 / ‖dyn c i‖) ≤ ∑ _i ∈ J, 1 / L)
    apply le_trans _ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*((M:ℝ)+1)) p v)
    rw [← Finset.sum_filter_add_sum_filter_not I f]
    apply le_trans (add_le_add Z Y)
    field_simp
    linarith

public theorem mass (s : 1 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {q : ℕ} {d : ℝ} {I : Finset ℕ},
      c ∉ attracting → 0 < d → Wide c q d →
      (∀ i ∈ I, i ≤ q ∧ dist (critical i c) c ≤ T*d) →
      (∑ i ∈ I, ‖dyn c i‖⁻¹) ≤ C := by
  obtain ⟨C,p,H⟩ := mass_from s
  refine ⟨C/(1/(128*T)),by positivity,?_⟩
  intro c q d I x e h V
  exact H e h (by positivity) (fun i v ↦ ⟨(V i v).1,(V i v).2,
    (floor s x e h (V i v).1 (V i v).2).le⟩)

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
