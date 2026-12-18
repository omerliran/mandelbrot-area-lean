module

public import MandelbrotArea.SurgeryGainLagRetain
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
# All critical values through the clear interval vary little at thick recurrent parameters
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace GainLag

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
open LastDisk
open Margins

public theorem variation (s : InfiniteReturns c) (h : ThickAt MandelbrotArea.M c)
    (p : 0 < δ) (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d : ℝ} {n : ℕ}, 2 ≤ n → 0 < d → d < η →
      Schottky.clear c ((1+δ)*d) n → ∀ j ≤ n, 0 < j →
      ∀ x ∈ closedBall c d, dist (critical j x) (critical j c) < ε := by
  let u := δ/4
  have v : 0 < u := by unfold u;positivity
  have z : 0 < 1+u := by positivity
  obtain ⟨B,b,F⟩ := room s.exceptional_mem (show 0 < 2*u by positivity) 0
  obtain ⟨σ,q,G⟩ := image_or_small (one_pos.trans_le b)
    (show (0:ℝ) ≤ 1/(1+u) by positivity) ((div_lt_one z).mpr (by linarith only [v])) e
  obtain ⟨r,N,w,J⟩ := uniform_targets s.exceptional_mem.1 q 3
  obtain ⟨C,b',F'⟩ := room s.exceptional_mem (show 0 < 2*u by positivity) N
  obtain ⟨a,t,T⟩ := retain h v b'
  refine ⟨min a (r/(1+u)),lt_min t (div_pos w z),?_⟩
  intro d n l D y E j k i x m
  rw [show δ = 2*(2*u) by unfold u;ring] at E
  let R := (1+u)*d
  have P : 0 < R := mul_pos z D
  let f := fun w : ℂ ↦ c+(R:ℂ)*w
  have A : AnalyticOnNhd ℂ f disk :=
    fun _ _ ↦ analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have M : MapsTo f disk (ball c R) := by
    intro x h
    rw [mem_ball,dist_eq_norm,show f x = c+(R:ℂ)*x from rfl,add_sub_cancel_left,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg P.le]
    exact mul_lt_of_lt_one_right P (mem_ball_zero_iff.mp h)
  have U := G (fun w ↦ critical j (f w))
    (fun w a ↦ ((critical_entire _).analyticAt _).comp (A w a))
    (fun w b ↦ F l D E _ k i _ (ball_subset_ball (show R ≤ (1+2*u)*d by
      unfold R;linarith only [mul_pos v D]) (M b)))
  have Z : f 0 = c := by simp [f]
  simp only [Z] at U
  rcases U with U|U
  · obtain ⟨z',g,i',o,V⟩ := J _ (Visits.orbit_frontier s j)
    obtain ⟨w,H,rfl⟩ := U g
    have L : R < r := (lt_div_iff₀' z).mp (lt_min_iff.mp y).2
    have Y := V _ (ball_subset_ball L.le (M H))
    rw [point_critical] at Y
    exact (Y.not_ge (T D (lt_min_iff.mp y).1.le
      (F' l D E _ (by omega) (by omega)) _ (M H))).elim
  have W : f ((x-c)/(R:ℂ)) = x := by
    unfold f
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr P.ne'),add_sub_cancel]
  have Q : ‖(x-c)/(R:ℂ)‖ ≤ 1/(1+u) := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg P.le,← dist_eq_norm,div_le_iff₀ P]
    unfold R
    rw [← mul_assoc,div_mul_cancel₀ _ z.ne',one_mul]
    exact mem_closedBall.mp m
  simpa only [W] using U _ Q

end GainLag

end
end MandelbrotArea.Periods.Surgery
