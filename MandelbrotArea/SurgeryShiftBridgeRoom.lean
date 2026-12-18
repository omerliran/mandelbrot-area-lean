module

public import MandelbrotArea.SurgeryShiftBridgeCompare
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
# Uniform log control from a separated contact in a larger disk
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

public structure Room (p : MeetingAt) (B : ℝ) : Prop where
  core : Punctures.Core p.c p.R (p.r+p.D) p.D p.H
  bound : ∀ z ∈ ball p.c (p.r+p.D), dist z (p.g z) ≤ B*dist z (p.Q z)

@[expose] public def charge (H T B : ℝ) :=
  1 + (1+B)*Punctures.cost H (Punctures.cost H (2*T*B))

public lemma charge_one (k : 1 ≤ T) (b : 1 ≤ B) (H : ℝ) :
    1 ≤ charge H T B := by
  have y : 1 ≤ 2*T*B := one_le_mul_of_one_le_of_one_le (by linarith only [k]) b
  have u := cost_one (cost_one y H) H
  exact le_add_of_nonneg_right (by positivity)

public lemma Room.all (h : Room m₀ B) (k : 1 ≤ T) (b : 1 ≤ B) (d : Displaced m₀ T) :
    All m₀ (Punctures.cost m₀.H 1*charge m₀.H T B+charge m₀.H T B) := by
  have p : Punctures.Core m₀.c (m₀.r+m₀.D) m₀.r m₀.D m₀.H :=
    ⟨m₀.core.pos,le_of_eq (add_comm _ _),m₀.core.scale⟩
  have l := le_add_of_nonneg_right (a:=m₀.r) m₀.core.pos.le
  apply ShiftBridge.all (charge_one k b _) p (by linarith only [h.core.room,m₀.core.pos])
  intro Y u z v
  have t := u.contact h.core l k b d (h.bound _ (p.inside m₀.center))
  have y : 1 ≤ 2*T*B := one_le_mul_of_one_le_of_one_le (by linarith only [k]) b
  have F := u.compare h.core (closedBall_subset_closedBall l m₀.loc)
    (ball_subset_closedBall v) (cost_one y _) m₀.ana m₀.protectedQ t
  unfold charge
  linarith only [dist_triangle (Y z) (m₀.Q z) (m₀.g z),dist_triangle_left (m₀.Q z) (m₀.g z) z,
    F,h.bound _ v,mul_le_mul_of_nonneg_left F (zero_le_one.trans b)]

public theorem bridge (k : 1 ≤ T) (b : 1 ≤ B) (H A : ℝ) (u : 0 < L) (q : ℕ) :
    ∃ C α : ℝ, 1 ≤ C ∧ 0 < α ∧ ∀ {p : MeetingAt} {J : ℕ} {M : ℝ},
      p.H = H → Room p B → Displaced p T → p.c ∉ attracting →
      p.n < q*(J+1) → 0 < M → (∀ i ≤ p.n, M ≤ ‖dyn p.c i‖) →
      (∀ y, Earlier p.c J y → dist (p.g p.c) (p.Q p.c) ≤ L * dist y p.c) →
      ‖deriv ((quad p.c)^[p.n]) (p.Q p.c)‖ ≤ A*M →
      ‖deriv ((quad p.c)^[p.n]) (p.g p.c)‖ ≤ C*M ∧
      InjOn ((quad p.c)^[p.n]) (ball (p.g p.c) (α * dist (p.g p.c) (p.Q p.c))) := by
  have y := charge_one k b H
  have v := cost_one le_rfl H
  obtain ⟨C,α,c,r,h⟩ := transport
    (by positivity : 0 ≤ Punctures.cost H 1*charge H T B+charge H T B)
    (one_pos.trans_le k) H A u q
  refine ⟨C,α,c,r,?_⟩
  rintro p J M rfl w z
  exact h rfl (w.all k b z) z

end ShiftBridge

end
end MandelbrotArea.Periods.Surgery
