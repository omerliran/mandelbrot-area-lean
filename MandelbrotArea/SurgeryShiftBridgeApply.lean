module

public import MandelbrotArea.SurgeryShiftBridgeInside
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
# Injectivity at the precritical point of a separated contact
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

@[expose] public def Moving (c : ℂ) (W : ℂ → ℂ) (i : ℕ) (T : ℝ) :=
  ‖critical i c‖^2 ≤ T * dist (follow W c) (critical (i+1) c)

public lemma ReturnAt.displaced (u : ReturnAt c a R δ B i j n W)
    (p : 0 < δ) (h : Moving c W i T) : Displaced (u.meeting p) T := by
  change dist c (critical (i+1) c) ≤ T * dist (follow W c) (critical (i+1) c)
  rwa [dist_comm c,Gap.square_distance]

public lemma ReturnAt.clearance (u : ReturnAt c a R δ B i j n W)
    (p : 0 < δ) (h : Room (u.meeting p) K) (k : 1 ≤ K)
    (r : Earlier c (n+1) y) :
    dist (follow W c) (critical (i+1) c) ≤ (K+1)*B * dist y c := by
  obtain ⟨l,m,g⟩ := r
  have a := u.scale y ⟨l,Nat.le_of_lt_succ m,g⟩
  have b : dist c (follow W c) ≤ K * dist c (critical (i+1) c) :=
    h.bound c (mem_ball_self (add_pos (u.meeting p).pos (u.meeting p).core.pos))
  rw [dist_comm c (critical _ _),Gap.square_distance] at b
  have d := dist_triangle_left (follow W c) (critical (i+1) c) c
  rw [dist_comm c (critical _ _),Gap.square_distance] at d
  linarith only [b,d,a,mul_le_mul_of_nonneg_left a (zero_le_one.trans k)]

public theorem apply_bridge (p : 0 < δ) (b : 1 ≤ B) (t : 1 ≤ T) (A : ℝ) :
    ∃ C α : ℝ, 1 ≤ C ∧ 0 < α ∧ ∀ {c a : ℂ} {R : ℝ} {i j n : ℕ}
      {W : ℂ → ℂ} {M : ℝ}, ReturnAt c a R δ B i j n W → Moving c W i T →
      0 < M → (∀ l ≤ j, M ≤ ‖dyn c l‖) →
      ‖deriv ((quad c)^[j]) (critical (i+1) c)‖ ≤ A*M →
      ‖deriv ((quad c)^[j]) (follow W c)‖ ≤ C*M ∧
      InjOn ((quad c)^[j]) (ball (follow W c) (α * dist (follow W c) (critical (i+1) c))) := by
  obtain ⟨K,k,h⟩ := inside p b
  obtain ⟨C,α,g,w,y⟩ := bridge t k (2*(1+2/δ)) A
    (by positivity : 0 < (K+1)*B) 1
  refine ⟨C,α,g,w,?_⟩
  intro c a R i j n W M u m s d e
  exact y (p:=u.meeting p) (J:=n+1) rfl (h u) (u.displaced p m) u.outside
    (show j < 1*(n+1+1) by have := u.final; omega) s d (fun _ z ↦ u.clearance p (h u) k z) e

end ShiftBridge

end
end MandelbrotArea.Periods.Surgery
