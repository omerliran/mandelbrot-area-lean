module

public import MandelbrotArea.SurgeryFiniteSheetDisk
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
# An upper bound across finitely many exceptions, including zeros of both signs
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace FiniteSheet

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open Contacts Rigidity


public theorem upper (q : ℕ) (L : ℝ) (u : 1 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c R D r x f}, FewHits f c R q → Omits f c (2*D) →
      0 < D → r + 5*D ≤ R → r ≤ D*L → x ∈ closedBall c r → ‖f c‖ ≤ B → ‖f x‖ ≤ K := by
  obtain ⟨n,net⟩ := capacity 3 (safe_pos (margin_pos q))
  let T := Punctures.cost 2 B
  have o : 1 ≤ T := Punctures.cost_one u _
  refine ⟨grow T n (Punctures.count 0 L),grow_one o _ _,?_⟩
  intro c R D r x f h v p j k t y
  let S := fun i z ↦ ∀ w ∈ closedBall z D, ‖f w‖ ≤ grow T n i
  have d : Punctures.Core c (2*D) D D 2 := ⟨p,by linarith only,by linarith only⟩
  have b : S 0 c := by
    intro w l
    rw [grow]
    have a : ‖f w‖ ≤ T := d.apply (mem_closedBall_self p.le) l v u y
    linarith only [a,o]
  have a : c ∈ closedBall c r := mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp t))
  have e : dist c x ≤ D*Punctures.span 0 (Punctures.count 0 L) := by
    rw [dist_comm]
    exact ((mem_closedBall.mp t).trans k).trans
      (mul_le_mul_of_nonneg_left (count_spec 0 L) p.le)
  have w : S (Punctures.count 0 L) x := by
    apply Punctures.travel (P:=S) (convex_closedBall c r) a p b _ t e
    intro i z _ y g l d w m
    have b' := grow_one o n i
    have f' : ‖f w‖ ≤ Contacts.lift (grow T n i) n := by
      apply disk_bound h net p _ _ b' d
      · linarith only [l,mem_closedBall.mp m,p,dist_triangle w y z,
          mul_lt_mul_of_pos_left (Punctures.step_small (0+i)) p]
      linarith only [mem_closedBall.mp m,mem_closedBall.mp g,dist_triangle w y c,j]
    rw [grow]
    linarith only [f',lift_one b' n]
  exact w x (mem_closedBall_self p.le)

end FiniteSheet

end
end MandelbrotArea.Periods.Surgery
