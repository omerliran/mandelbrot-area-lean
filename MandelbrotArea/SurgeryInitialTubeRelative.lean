module

public import MandelbrotArea.SurgeryInitialTubeLog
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
# A scale-free relative lower bound from the initial critical values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace InitialTube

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

@[expose] public def Initial (c : ℂ) (n m : ℕ) (B : ℝ) :=
  ∀ j < m, ‖critical n c‖ ≤ B*‖critical j c‖

public theorem relative (q : ℕ) (b : 1 ≤ B) (t : 1 ≤ T) (h : 1 ≤ K)
    (a : 0 < η) (e : η ≤ 1) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c x : ℂ} {n m i : ℕ} {d : ℝ},
      c ∉ attracting → 0 < d → n ≤ q*m → Initial c n m B → i < n →
      ‖critical i c‖ ≤ T*‖critical n c‖ → x ∈ PhaseTube.region c n K η d →
        ‖critical i c‖ ≤ L*‖(quad c)^[i] x‖ := by
  obtain ⟨C,o,F⟩ := ShortLift.control ((one_le_div a).mpr (e.trans h)) q
  have u := one_le_mul_of_one_le_of_one_le t b
  have p := one_pos.trans_le t
  have r := one_pos.trans_le b
  refine ⟨T*B*C,one_le_mul_of_one_le_of_one_le u o,?_⟩
  intro c x n m i d s v w H l z j
  by_cases X : ∀ k < m, C*‖(quad c)^[i] x‖ ≤ ‖critical k c‖
  · have D : dist c x ≤ (K/η)*(η*d) := by
      rw [dist_comm,← mul_assoc,div_mul_cancel₀ _ a.ne']
      exact j.1
    have G : ShortLift.Free c x i (η*d) :=
      fun _ L y Y ↦ j.2 y ⟨_,L.trans_lt l,Y⟩
    have P := (F s (norm_pos_iff.mpr (PhaseTube.free v a j l)) (mul_pos a v)
      D G (l.le.trans w) X le_rfl).1
    rw [← critical_eq] at P
    exact P.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans o) u) (norm_nonneg _))
  push Not at X
  obtain ⟨k,y,Y⟩ := X
  linarith only [z,mul_le_mul_of_nonneg_left (H k y) p.le,
    mul_le_mul_of_nonneg_left Y.le (mul_pos p r).le]

end InitialTube

end
end MandelbrotArea.Periods.Surgery
