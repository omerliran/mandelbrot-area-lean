module

public import MandelbrotArea.SurgeryInnerBridgeSlope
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
# Bounding a marked displacement using the start of the dynamic corridor
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace PrefixPacking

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
open Gap.PhaseTube

public lemma start (u : Growth.Crossing S δ a x) (h : x ≠ a) : a ∈ S := by
  by_contra e
  exact h (u (fun y ↦ y=a) rfl (fun _ w _ _ _ b ↦ (e (b ▸ w)).elim))

public lemma close (s : c ∉ attracting) (i₀ : i < m) (h : 0 < η)
    (u : Growth.Crossing (Tube c {z | Earlier c m z} K η (dist x c)) δ c x) (e : x ≠ c) :
    dist x c ≤ Span.scaleCost/η*‖critical i c‖^2 := by
  obtain ⟨y,⟨l,t,k⟩,v⟩ := Span.first_root s i
  have a := (start u e).2 y ⟨l,t.trans_lt i₀,k⟩
  rw [dist_comm c y] at a
  rw [div_mul_eq_mul_div,le_div_iff₀' h]
  exact a.trans v

public lemma near (b : 1 ≤ B) (t : 1 ≤ T) (o : η ≤ 1/(2*B))
    (h : Gap.Shielded c i B) (p : 0 < d) (a : d = ‖critical i c‖^2)
    (w : dist x c ≤ 1/(2*B)*d) (v : 0 < δ) :
    Growth.Crossing (Gap.PhaseTube.region c i T η d) δ c x := by
  have y := one_pos.trans_le b
  have e : 0 < 1/(2*B)*d := by positivity
  refine Crossing.convex (convex_closedBall c (1/(2*B)*d)) ?_ v
    (mem_closedBall_self e.le) (mem_closedBall.mpr w)
  intro z k
  have j := mem_closedBall.mp k
  constructor
  · exact j.trans (mul_le_mul_of_nonneg_right
      (((div_le_one (by positivity)).mpr (by linarith only [b])).trans t) p.le)
  rintro r ⟨l,g,u⟩
  have J := h _ g.le r u
  rw [← a] at J
  have W : 2*(1/(2*B)*d) ≤ dist r c :=
    (le_of_eq (by field_simp : 2*(1/(2*B)*d) = d/B)).trans ((div_le_iff₀' y).mpr J)
  exact (mul_le_mul_of_nonneg_right o p.le).trans
    (by linarith only [W,j,dist_triangle_left r c z,dist_comm z c])

end PrefixPacking

end
end MandelbrotArea.Periods.Surgery
