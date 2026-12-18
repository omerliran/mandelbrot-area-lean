module

public import MandelbrotArea.SurgeryMassLiftRate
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
# The cumulative bound yields injection at the end of the corridor
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace MassLift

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
open ShortLift

public theorem station (k : 1 ≤ K) (e : 0 < η) (v : η ≤ 1) (a : 0 < ι) (A : ℝ) (N : ℕ) :
    ∃ C α ε : ℝ, 1 ≤ C ∧ 0 < α ∧ 0 < ε ∧
    ∀ {c x w : ℂ} {m J : ℕ} {M d : ℝ}, c ∉ attracting → 0 < M → 0 < d → 0 < J → m ≤ N*J →
      MassLift.Bound c ((quad c)^[m] x) m J (ι*d*M) (C*(d*M)) →
      M ≤ ‖deriv ((quad c)^[m]) x‖ → ‖deriv ((quad c)^[m]) x‖ ≤ A*M → w ∈ Tube x {z | Earlier c m z} K η d →
      Crossing (Tube x {z | Earlier c m z} K η d) (ε*d) x w →
      InjOn ((quad c)^[m]) (ball w (α*d)) := by
  have p := half_pos e
  have u : η/2 ≤ 1 := by linarith only [v]
  obtain ⟨L,_,h⟩ := MassLift.tube k e v a N
  let T := max (Real.exp 10) (max A (L/(η/2)))
  have y : Real.exp 10 ≤ T := le_max_left _ _
  have t : A ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have r : L ≤ T*(η/2) := (div_le_iff₀ p).mp
    (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨B,b,f⟩ := Gap.Local.transport K p y
  have hB := one_pos.trans_le ((large_one y).trans b)
  have L : 0 ≤ Growth.distortion B := by unfold Growth.distortion; positivity
  have E₀ := mul_pos step_pos p
  refine ⟨B^3+1,Growth.step*(η/2)/(2*(Growth.distortion B+1)),Growth.step*(η/2),
    le_add_of_nonneg_left (by positivity),div_pos E₀ (by positivity),E₀,?_⟩
  intro c x w m J M d s P D O I₀ U V Z w' X
  let F := fun z ↦ (quad c)^[m] z - (quad c)^[m] x
  have E := iterate_entire c m
  have Y : AnalyticOnNhd ℂ F univ := E.sub analyticOnNhd_const
  have W (z : ℂ) : deriv F z = deriv ((quad c)^[m]) z :=
    ((E z (mem_univ _)).differentiableAt.hasDerivAt.sub_const _).deriv
  have T' := one_pos.trans_le (large_one y)
  have N : Growth.Control F x (η/2*d) (d*M) T := by
    constructor
    · simp only [F,sub_self,norm_zero]; positivity
    rw [W,mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) u).trans
      ((mul_le_mul_of_nonneg_left (Z.trans (mul_le_mul_of_nonneg_right t P.le))
        D.le).trans_eq (by ring))
  have G (z) (m' : z ∈ Tube x {z | Earlier c m z} K η d) (y) (q' : y ∈ closedBall z (η/2*d)) :
      Gap.Local.Test F y (η/2*d) (d*M) T B := by
    intro J
    have H : dist ((quad c)^[m] y) ((quad c)^[m] x) + d*M ≤ (B^3+1)*(d*M) := by
      rw [add_mul,one_mul,dist_eq_norm]
      exact add_le_add J.1 le_rfl
    have I := (h s D O I₀ U H P V m' q').trans
      (mul_le_mul_of_nonneg_right r (norm_nonneg (deriv ((quad c)^[m]) y)))
    rw [Growth.Floor,W,sq]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left I D.le).trans_eq (by ring))
      (le_add_of_nonneg_right (norm_nonneg _)) (by positivity) (by positivity)
  rw [mul_assoc] at X
  have J := f Y (mul_pos D P) D (fun _ b ↦ b.1) X N G
  rw [div_mul_eq_mul_div,mul_assoc Growth.step]
  have I := Gap.Local.inject Y (mul_pos p D) (mul_pos D P) (y.trans b) J
    (fun _ l ↦ (G w w' _ l).adjust (mul_pos D P) (mul_pos p D) b hB.le le_rfl)
  exact fun _ m' _ n' h' ↦ I m' n' (congrArg (· - (quad c)^[m] x) h')

public theorem flow (k : 1 ≤ K) (e : 0 < η) (v : η ≤ 1) (a : 0 < ι) (A : ℝ) (N : ℕ) :
    ∃ C α : ℝ, 1 ≤ C ∧ 0 < α ∧
    ∀ {c x w : ℂ} {m J : ℕ} {M d : ℝ}, c ∉ attracting → 0 < M → 0 < d → 0 < J → m ≤ N*J →
      MassLift.Bound c ((quad c)^[m] x) m J (ι*d*M) (C*(d*M)) →
      M ≤ ‖deriv ((quad c)^[m]) x‖ → ‖deriv ((quad c)^[m]) x‖ ≤ A*M → w ≠ x →
      (∀ δ : ℝ, 0 < δ → Crossing (Tube x {z | Earlier c m z} K η d) (δ*d) x w) →
      InjOn ((quad c)^[m]) (ball w (α*d)) := by
  obtain ⟨C,α,ε,w,z,q,h⟩ := MassLift.station k e v a A N
  refine ⟨C,α,w,z,?_⟩
  intro c x y m J M d s P D O I₀ U V Z l X
  exact h s P D O I₀ U V Z ((X _ q).end_mem l) (X _ q)

end MassLift

end
end MandelbrotArea.Periods.Surgery
