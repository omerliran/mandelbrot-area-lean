module

public import MandelbrotArea.SurgeryRootFloorDiskOrComponent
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Coverage from a weakly separated unshielded return
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

variable {S : Set ℂ} {b q : ℕ} {h ρ α β : ℝ}

public theorem eventual_disk (b : ℕ) (a : 1 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {c : ℂ}, c ∉ attracting → ¬ Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K → ∀ t : ℕ, n+1 ≤ b*t →
        (∀ i < t, 2*‖critical n c‖ ≤ ‖critical i c‖) →
        Backward.Inverse c (critical n c) c n (δ*‖critical n c‖) := by
  obtain ⟨δ,D,p,v,w,H⟩ := disk_or_component b a
  refine ⟨δ,p,v,?_⟩
  intro c s f
  by_contra bad
  apply f
  apply VariableDisk.repeated w
  rw [frequently_atTop]
  intro N
  obtain ⟨n,q,y⟩ := ((not_eventually.mp bad).and_eventually (eventually_ge_atTop (b*N))).exists
  push Not at q
  obtain ⟨k,t,I,h,B⟩ := q
  obtain ⟨U,L,_,Z⟩ := (H s I h k).resolve_right B
  have M : N < t := lt_of_not_ge fun l ↦
    (show b*N < b*t by omega).not_ge (Nat.mul_le_mul_left _ l)
  exact ⟨period U-1,by omega,U,by omega,Z⟩

/-- When shielding is unavailable, a fixed factor of two is enough
for coverage at any fixed initial fraction. -/
public theorem unshielded_coverage (b : ℕ) (a : 1 ≤ K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∉ attracting →
      (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K ∧ ¬ Shielded c n B ∧
        ∃ t : ℕ, n+1 ≤ b*t ∧ ∀ i < t, 2*‖critical n c‖ ≤ ‖critical i c‖) →
      Ample c := by
  obtain ⟨δ,p,v,Y⟩ := eventual_disk b a
  refine ⟨2*K/δ,(le_div_iff₀ p).mpr (by linarith only [a,v]),?_⟩
  intro c s G
  by_contra f
  obtain ⟨n,⟨k,F,t,I,h⟩,W⟩ := (G.and_eventually (Y s f)).exists
  exact F (disk_shield s p v k (W k t I h))

/-- Under failure, every early fraction must contain a visit to
the open double disk at late unshielded returns. -/
public theorem unshielded_early (b : ℕ) (a : 1 ≤ K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∉ attracting → ¬ Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K → ¬ Shielded c n B →
        ∃ i : ℕ, b*i ≤ n ∧ ‖critical i c‖ < 2*‖critical n c‖ := by
  obtain ⟨B,p,W⟩ := unshielded_coverage b a
  refine ⟨B,p,?_⟩
  intro c s f
  filter_upwards [not_frequently.mp (fun g ↦ f (W s g))] with n e k z
  by_contra! y
  apply e
  by_cases b₀ : b = 0
  · subst b
    have v := norm_pos_iff.mpr (LocalSize.no_zero s n)
    linarith only [y n (by simp),v]
  have V := Nat.div_add_mod n b
  have t := Nat.mod_lt n (Nat.pos_of_ne_zero b₀)
  refine ⟨k,z,n/b+1,?_,?_⟩
  · rw [Nat.mul_add,Nat.mul_one]
    omega
  intro i h
  apply y
  have q := Nat.mul_le_mul_left b (show i ≤ n/b by omega)
  omega

end
end MandelbrotArea.Periods.Surgery.RootFloor
