module

public import MandelbrotArea.SurgeryVariableDiskGate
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
# Near visits force failure of central univalence at their difference
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace MassClock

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

/-- At this spatial scale the iterate at time `j+1` fails to be injective. -/
@[expose] public def Fold (c : ℂ) (j : ℕ) (r : ℝ) : Prop :=
  ¬ InjOn ((quad c)^[j+1]) (ball c (256*r^2))

public theorem collision (s : c ∉ attracting) (p : 0 < r)
    (a : dist x c ≤ r^2) (b : dist ((quad c)^[j+1] x) c ≤ r^2) :
    Fold c j r := by
  intro H
  have e := pow_pos p 2
  have G := ((iterate_entire c (j+1)).mono (subset_univ (ball c (256*r^2))))
  have U : 256*r^2*‖deriv ((quad c)^[j+1]) c‖/4 ≤ dist ((quad c)^[j+1] c) c := by
    by_contra! w
    rw [dist_comm] at w
    obtain ⟨y,t,F⟩ := koebe_quarter' G H (mem_ball.mpr w)
    rw [iterate_succ_apply',quad] at F
    have Z := add_right_cancel (F.trans (zero_add c).symm)
    have X := H.deriv_ne_zero isOpen_ball t (iterate_entire c (j+1) y (mem_univ _))
    rw [(state _ _ _).2.deriv,Rigidity.precritical_zero (Nat.lt_succ_self j)
      (eq_zero_of_pow_eq_zero Z)] at X
    exact X rfl
  have V := (physical_growth G H (z:=x) (by linarith only [a,e])).1
  have f := norm_nonneg (deriv ((quad c)^[j+1]) c)
  have D : dist ((quad c)^[j+1] c) c ≤ 2*r^2*‖deriv ((quad c)^[j+1]) c‖+r^2 := by
    linarith only [dist_triangle_left ((quad c)^[j+1] c) c ((quad c)^[j+1] x),
      V,b,mul_le_mul_of_nonneg_right a f]
  apply s
  refine mem_iUnion.mpr ⟨j+1,disk_attracts (z:=c) (show 0 < 2*r^2 by positivity)
    (by linarith only [e] : 2*r^2 < 4*r^2) ?_⟩
  intro z l
  have X := mem_ball.mp l
  have Y := (physical_growth G H (z:=z) (by linarith only [X,e])).1
  rw [mem_closedBall]
  linarith only [Y,dist_triangle ((quad c)^[j+1] z) ((quad c)^[j+1] c) c,
    mul_le_mul_of_nonneg_right X.le f,U,D,e]

public lemma next (a : ‖critical i c‖ ≤ r) : dist (critical (i+1) c) c ≤ r^2 := by
  rw [critical_eq,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow,
    ← critical_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) a 2

public theorem difference (s : c ∉ attracting) (p : 0 < r)
    (a : ‖critical i c‖ ≤ r) (b : ‖critical j c‖ ≤ r) (l : i < j) :
    Fold c (j-i-1) r := by
  apply collision s p (next a)
  rw [critical_eq,← iterate_add_apply,show j-i-1+1+(i+1) = j+1 by omega,
    ← critical_eq]
  exact next b

/-- The largest time through which the disk around the critical value
is still carried univalently. -/
public structure Initial (c : ℂ) (m : ℕ) (r : ℝ) : Prop where
  fold : Fold c m r
  clear : ∀ j < m, ¬ Fold c j r

public theorem initial (s : c ∉ attracting) (p : 0 < r)
    (h : ‖critical n c‖ ≤ r) : ∃ m ≤ n, Initial c m r := by
  have F : Fold c n r := collision s p (x:=c) (by rw [dist_self]; positivity) (by rw [← critical_eq]; exact next h)
  have E : ∃ j, Fold c j r := ⟨n,F⟩
  exact ⟨Nat.find E,Nat.find_min' E F,Nat.find_spec E,fun _ l ↦ Nat.find_min E l⟩

public lemma Initial.gap (H : Initial c m r) (s : c ∉ attracting) (p : 0 < r)
    (a : ‖critical i c‖ ≤ r) (b : ‖critical j c‖ ≤ r) (l : i < j) :
    m+(i+1) ≤ j := by
  have y := le_of_not_gt fun h ↦ H.clear _ h (difference s p a b l)
  omega

public lemma Initial.inj (H : Initial c m r) (l : k ≤ m) :
    InjOn ((quad c)^[k]) (ball c (256*r^2)) := by
  cases k with
  | zero => exact injOn_id _
  | succ k => exact not_not.mp (H.clear k l)

end MassClock

end
end MandelbrotArea.Periods.Surgery
