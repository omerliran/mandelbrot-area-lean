module

public import MandelbrotArea.SurgeryShiftBridgeRoom
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# The shifted point at a parameter return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShiftBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

variable {m₀ : MeetingAt}

public structure ReturnAt (c a : ℂ) (R δ B : ℝ) (i j n : ℕ) (W : ℂ → ℂ) : Prop where
  outside : c ∉ attracting
  pos : 0 < R
  prior : Schottky.clear c R (n+1)
  first : Schottky.clear c R (i+1+j)
  room : (1+δ)*dist a c ≤ R
  initial : i ≤ n
  final : j ≤ n
  scale : ∀ y ∈ zeros c n, ‖critical i c‖^2 ≤ B * dist y c
  branch : Pull c R (j+1) W
  contact : W a = critical i a

@[expose] public def follow (W : ℂ → ℂ) := fun x ↦ quad x (W x)

public lemma follow_dist (W : ℂ → ℂ) (x : ℂ) : dist (follow W x) x = ‖W x‖^2 := by
  rw [follow,quad,dist_eq_norm,add_sub_cancel_right,norm_pow]

namespace ReturnAt
variable (h₀ : ReturnAt c a R δ B i j n W)
include h₀

public lemma goal : follow W a = critical (i+1) a := by
  rw [follow,h₀.contact,critical_eq,critical_eq,iterate_succ_apply']

public lemma positive : 0 < dist a c := by
  apply dist_pos.mpr
  rintro rfl
  apply LocalSize.no_zero h₀.outside (i+(j+1))
  rw [← critical_split,← h₀.contact]
  exact h₀.branch.ends _ (mem_ball_self h₀.pos)

public lemma free : Schottky.clear c R j :=
  fun _ m _ l ↦ h₀.prior _ m _ (l.trans (Nat.lt_succ_of_le h₀.final))

public lemma untouched (u : z ∈ ball c R) : critical (i+1) z ∉ marks z j := by
  rintro (h|⟨l,p,t⟩)
  · apply h₀.prior _ u i (Nat.lt_succ_of_le h₀.initial)
    have d := Gap.square_distance z i
    rw [h,dist_self] at d
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp d.symm)
  rw [critical_split] at t
  exact h₀.first _ u _ (Nat.add_lt_add_left p _) t

public lemma safe (u : z ∈ ball c R) : follow W z ∉ marks z j := by
  rintro (h|⟨l,p,t⟩)
  · exact h₀.branch.forward.ne h₀.prior (Nat.lt_succ_of_le h₀.final) z u h
  exact depth_lt h₀.free u p le_rfl t (h₀.branch.forward.ends _ u)

end ReturnAt

end ShiftBridge

end
end MandelbrotArea.Periods.Surgery
