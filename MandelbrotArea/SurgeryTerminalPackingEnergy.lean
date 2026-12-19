module

public import MandelbrotArea.SurgeryTerminalPackingCount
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
# High moment bounds from individual derivative bounds alone
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace TerminalPacking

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
open QuadTransfer.Bands QuadTransfer.Bands.Test QuadTransfer.Bands.Test.Prefix
open VariableDisk

public theorem mass (s : c ∉ attracting) (u : Contacts.Deep c n 2)
    (k : 1 ≤ K) (a : 1 ≤ A) (w : 0 ≤ ω) (e : ‖dyn c (n+1)‖ ≤ K)
    (h : Slope c n A ω) (p : 0 ≤ t)
    (y : ∀ i ∈ I, i < n ∧ stretch c n i ≤ t) :
    (∑ i ∈ I, ‖dyn c (i+1)‖⁻¹) ≤ (512*(K*A))^2*A * Real.exp ((4+3*ω)*t) := by
  have d := one_le_mul_of_one_le_of_one_le a (Real.one_le_exp_iff.mpr (mul_nonneg w p))
  have V (i) (l : i ∈ I) :
      i < n ∧ ‖critical i c‖ ≤ Real.exp t*‖critical n c‖ ∧
      ‖dyn c (i+1)‖⁻¹ ≤ A*Real.exp (ω*t) := by
    obtain ⟨r,z⟩ := y i l
    refine ⟨r,?_,(h i r).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left z w)) (by positivity))⟩
    rw [← div_le_iff₀ (norm_pos_iff.mpr (LocalSize.no_zero s n)),← Timing.radial s]
    exact Real.exp_le_exp.mpr z
  apply (inverse_mass s u (Real.one_le_exp_iff.mpr p) k d e V).trans_eq
  rw [show (4+3*ω)*t = (4:ℕ)*t+(3:ℕ)*(ω*t) by push_cast; ring,
    Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul]
  ring

public theorem energy (k : 1 ≤ K) (a : 1 ≤ A) (w : 0 ≤ ω) (l : 4+3*ω < (m:ℝ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → Contacts.Deep c n 2 →
      ‖dyn c (n+1)‖ ≤ K → Slope c n A ω → High.energy c n m ≤ B := by
  have d : 0 < 1-Real.exp (-((m:ℝ)-(4+3*ω))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sub_pos.mpr l)))
  let C := (512*(K*A))^2*A*Real.exp (4+3*ω)
  refine ⟨C/_,div_pos (by unfold C; positivity) d,?_⟩
  intro c n s h e g
  apply Timing.annular s (Powers.weaker h (by norm_num)) (by positivity) l
    (by unfold C; positivity)
  intro t p I y
  apply (mass s h k a w e g (show 0 ≤ t+1 by positivity)
    (fun i z ↦ ⟨(y i z).1,(y i z).2.2.le⟩)).trans_eq
  unfold C
  rw [mul_add _ t,mul_one,Real.exp_add]
  ring

/-- The converse loses no powers and needs no deep return. -/
public theorem slope (s : c ∉ attracting) (u : High.energy c n m ≤ B) :
    Slope c n B m := by
  intro i l
  have h := (High.single l c m).trans u
  rw [Real.exp_nat_mul,Timing.radial s]
  have d := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have g := norm_pos_iff.mpr (LocalSize.no_zero s i)
  apply le_of_mul_le_mul_left _ (pow_pos (div_pos d g) m)
  rw [← div_eq_mul_inv,mul_left_comm,← mul_pow,div_mul_div_cancel₀ g.ne',
    div_self d.ne',one_pow,mul_one]
  exact h

public lemma low_slope (s : c ∉ attracting) (k : 1 ≤ K)
    (h : Low c K (n+1)) (d : Contacts.Deep c n 1000) : Slope c n (512*K) 0 := by
  intro i l
  have x := low_floor s k h d (i+1) (Nat.succ_le_succ l.le)
  rw [zero_mul,Real.exp_zero,mul_one,← one_div,
    div_le_iff₀ (norm_pos_iff.mpr (no_short_of_out s (i+1)).nonzero),mul_comm]
  exact (div_le_iff₀ (by positivity)).mp x

public theorem low (k : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → Contacts.Deep c n 1000 →
      Low c K (n+1) → High.energy c n 5 ≤ B := by
  obtain ⟨B,b,G⟩ := energy k (show 1 ≤ 512*K by linarith only [k]) (le_refl (0:ℝ))
    (m:=5) (by norm_num)
  exact ⟨B,b,fun s h u ↦ G s (Powers.weaker h (by norm_num)) u.bounded (low_slope s k u h)⟩

end TerminalPacking

end
end MandelbrotArea.Periods.Surgery
