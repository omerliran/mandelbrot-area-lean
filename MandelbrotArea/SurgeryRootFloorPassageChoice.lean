module

public import MandelbrotArea.SurgeryRootFloorPassageExit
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
# A passage gives a controlled component or a uniform inverse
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

open RigidReturn RigidReturn.Extension
open LocalCubic.Target
variable {U T₀ : Set ℂ} {M : ℝ}

public theorem passage_floor (b : ℕ) (B : ℝ) (a : 1 ≤ K) :
    ∃ μ D : ℝ, 0 < μ ∧ μ ≤ 1 ∧ 0 < D ∧
      ∀ {c : ℂ} {n t : ℕ} {r : ℝ}, c ∉ attracting → 0 < r →
      n+1 ≤ (b+1)*t → Passage c (critical n c) t r B →
      ‖dyn c (n+1)‖ ≤ K → MissesScore c t n D →
      ∀ i : ℕ, t ≤ i → i+t < n → μ*r ≤ ‖critical i c‖ := by
  obtain ⟨C,D,u,v,Q⟩ := end_floor (b+1) a
  obtain ⟨A,p,F⟩ := passage_exit b B
  have y := one_le_mul_of_one_le_of_one_le p (one_le_mul_of_one_le_of_one_le u a)
  obtain ⟨μ,D',j,m,_,J⟩ := full_floor b y
  refine ⟨μ,max D D',j,m,v.trans_le (le_max_left ..),?_⟩
  intro c n t r s z I H k W i f L
  by_cases q : r ≤ ‖critical i c‖
  · exact (mul_le_of_le_one_left z.le m).trans q
  have R := lt_of_not_ge q
  obtain ⟨l,_,t₀,b₃,Y⟩ := last_middle (c:=c) (μ:=1) (r:=r)
    ⟨i,f,L,by simpa using R⟩
  have e₀ : i ≤ l := le_of_not_gt fun w ↦ R.not_ge (by simpa using Y i w L)
  have b₄ : ‖critical l c‖ < r := by simpa using b₃
  have U := Q s z I H.1 k (W.trim le_rfl (le_max_left ..))
  have G := (F s z I H (show l < n by omega) b₄ (fun j a b ↦ by simpa using Y j a b)).trans
    (mul_le_mul_of_nonneg_left U.2 (zero_le_one.trans p))
  rw [Nat.succ_mul] at I
  exact J s z (by omega) H.1 (by linarith only [b₄,z]) G
    (W.trim (by omega) (le_max_right ..)) i e₀

public theorem passage_choice (b : ℕ) (B : ℝ) (a : 1 ≤ K) :
    ∃ δ D : ℝ, 0 < δ ∧ 16*δ ≤ 1 ∧ 0 < D ∧
      ∀ {c : ℂ} {n t : ℕ} {r : ℝ}, c ∉ attracting → 0 < r → n+1 ≤ b*t →
      Passage c (critical n c) t r B → ‖dyn c (n+1)‖ ≤ K →
      (∃ U : ↑components, t < period U ∧ period U ≤ n+1 ∧ score c U ≤ D) ∨
      Backward.Inverse c (critical n c) c n (δ*r) := by
  obtain ⟨μ,D,p,o,v,Y⟩ := passage_floor b B a
  obtain ⟨δ,u,w,F⟩ := passage_inverse b B p o
  refine ⟨δ,D,u,w,v,?_⟩
  intro c n t r s r₀ I H k
  have i := I.trans (Nat.mul_le_mul_right _ (Nat.le_succ b))
  by_cases W : MissesScore c t n D
  · exact Or.inr (F s r₀ i H (Y s r₀ i H k W))
  unfold MissesScore at W
  push Not at W
  exact Or.inl W

end
end MandelbrotArea.Periods.Surgery.RootFloor
