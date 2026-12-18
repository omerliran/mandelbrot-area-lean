module

public import MandelbrotArea.SurgeryAdaptiveProductRegion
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
# Derivative comparison for the prefix of any full-depth contact
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace AdaptiveProduct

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
open PrefixPacking MovingProduct

public theorem marked (H : ℝ) (b : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c x : ℂ} {m i : ℕ} {R r D : ℝ},
      c ∉ attracting → Gap.Shielded c i B → i < m → 0 < r →
      Punctures.Core c R r D H → Schottky.clear c R m → x ∈ Rescaling.marks c m R r →
      ∀ y, Earlier c m y →
      dist ((quad c)^[i] x) (critical i c) ≤ C*dist y c*‖dyn c i‖ := by
  obtain ⟨K,η,k,o,l,v⟩ := Growth.contact_path H
  have u : 1 ≤ K := by linarith only [k]
  let T := Span.scaleCost/η
  have y : 1 ≤ T := (one_le_div o).mpr (l.trans Span.scale_one)
  have q := one_pos.trans_le b
  have p : 0 < η*(1/(2*B)) := by positivity
  have a : η*(1/(2*B)) ≤ 1/(2*B) := mul_le_of_le_one_left (by positivity) l
  have g := one_le_mul_of_one_le_of_one_le u y
  obtain ⟨M,m,f⟩ := region b g p
    (a.trans ((div_le_one (by positivity)).mpr (by linarith only [b])))
  refine ⟨M/η,(one_le_div o).mpr (l.trans m),?_⟩
  intro c x n i R r D s h t z F V X y Y
  have e : x ≠ c := by
    rintro rfl
    apply LocalSize.no_zero s n
    rw [critical_eq]
    exact marks_zero X (by linarith only [z,F.pos,F.room])
  have j := v z F V X e
  have E := PrefixPacking.close s t o (j _ p) e
  have W := Gap.PhaseHull.standard s b h
  have d := W.pos
  refine (f (x:=x) s h ?_).trans ?_
  · intro δ w
    rcases le_total (dist x c) (1/(2*B)*‖critical i c‖^2) with L|L
    · exact PrefixPacking.near b g a h d rfl L w
    exact PrefixPacking.far u o t j e L E w
  have l₀ := (PrefixPacking.start (j _ p) e).2 y Y
  rw [dist_comm c y] at l₀
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ o]
  linarith only [mul_le_mul_of_nonneg_left l₀ (zero_le_one.trans m)]

end AdaptiveProduct

end
end MandelbrotArea.Periods.Surgery
