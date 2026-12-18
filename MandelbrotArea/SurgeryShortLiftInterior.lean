module

public import MandelbrotArea.SurgeryShortLiftDistance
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
# A close encounter with the critical value controls the preceding iterate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShortLift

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

public lemma inner (G : Pullback c y i R g) (l : v ∈ disk) (e : g v = c)
    (u : ‖v‖ ≤ 1/2) :
    Backward.Inverse c (critical i c) c i (R/2) := by
  have j (w : ℂ) (m : w ∈ disk) : v+w/2 ∈ disk := by
    rw [Renorm.disk,mem_ball_zero_iff]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_div,Complex.norm_two]
    linarith only [u,mem_ball_zero_iff.mp m]
  refine ⟨fun w ↦ g (v+w/2),⟨half_pos G.pos,?_,?_⟩,by simp [e]⟩
  · exact fun w m ↦ (G.ana _ (j w m)).comp (f:=fun x ↦ v+x/2)
      (analyticAt_const.add analyticAt_id.div_const)
  intro w h
  have p := G.solves _ l
  rw [e,← critical_eq] at p
  rw [G.solves _ (j w h),p,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

public lemma close (G : Pullback c y i R g) (l : v ∈ disk) (e : g v = c)
    (a : ‖v‖ ≤ ε) (u : ε ≤ 1/2) :
    dist (g 0) c*‖dyn c i‖ ≤ 4*ε*R := by
  have d := (Univalent.recentered G.ana G.inj (mem_ball_zero_iff.mp l)).1
  rw [← dist_eq_norm,e] at d
  have t := G.slope l
  rw [e] at t
  change ‖dyn c i‖ * ‖deriv g v‖ = R at t
  have s : dist (g 0) c ≤ 4*ε*‖deriv g v‖ := by
    linarith only [d,mul_le_mul_of_nonneg_right (a.trans u)
      (dist_nonneg (x:=g 0) (y:=c)),mul_le_mul_of_nonneg_right
        (by linarith only [a,u] : 1+‖v‖ ≤ 2)
        (mul_nonneg (norm_nonneg (deriv g v)) (norm_nonneg v)),
      mul_le_mul_of_nonneg_left a (norm_nonneg (deriv g v))]
  linarith only [mul_le_mul_of_nonneg_right s (norm_nonneg (dyn c i)),congrArg (· * ε) t]

/-- A remaining suffix of length i has an inverse on a wide disk about
the critical value of that suffix. The preceding value is small. -/
public structure Stop (c y z : ℂ) (n : ℕ) (ε L : ℝ) : Prop where
  data : ∃ i j R, i+j+1 = n ∧ 0 < R ∧ R ≤ L ∧
    dist (critical i c) y ≤ ε*R ∧
    Backward.Inverse c (critical i c) c i (R/2) ∧
    ‖(quad c)^[j] z‖^2*‖dyn c i‖ ≤ 4*ε*R

public lemma stop (G : Pullback c y i R g) (b : g 0 = (quad c)^[n-i] z)
    (h : i < n) (l : v ∈ disk) (e : g v = c)
    (a : ‖v‖ ≤ ε) (u : ε ≤ 1/2) (t : R ≤ L) : Stop c y z n ε L := by
  have k := close G l e a u
  rw [b,show n-i=n-i-1+1 by omega,iterate_succ_apply',quad,dist_eq_norm,
    add_sub_cancel_right,norm_pow] at k
  refine ⟨i,n-i-1,R,by omega,G.pos,t,?_,inner G l e (a.trans u),k⟩
  rw [radius G l e,mul_comm ε]
  exact mul_le_mul_of_nonneg_left a G.pos.le

end ShortLift

end
end MandelbrotArea.Periods.Surgery
