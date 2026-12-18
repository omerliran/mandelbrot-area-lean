module

public import MandelbrotArea.SurgeryPrefixPackingStart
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
# Uniform injectivity of the prefix at every full-depth contact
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

public lemma far (k : 1 ≤ K) (o : 0 < η) (i₀ : i < m)
    (u : ∀ δ : ℝ, 0 < δ → Growth.Crossing
      (Tube c {z | Earlier c m z} K η (dist x c)) (δ*dist x c) c x)
    (e : x ≠ c) (w : 1/(2*B)*d ≤ dist x c) (h : dist x c ≤ T*d) (v : 0 < δ) :
    Growth.Crossing (Gap.PhaseTube.region c i (K*T) (η*(1/(2*B))) d) δ c x := by
  have y := dist_pos.mpr e
  have t := u _ (div_pos v y)
  rw [div_mul_cancel₀ _ y.ne'] at t
  apply t.mono
  intro z p
  constructor
  · rw [mul_assoc]
    exact p.1.trans (mul_le_mul_of_nonneg_left h (zero_le_one.trans k))
  rintro r ⟨l,b,g⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left w o.le).trans (p.2 r ⟨l,b.trans i₀,g⟩)

public theorem uniform (H : ℝ) (b : 1 ≤ B) :
    ∃ T M : ℝ, 1 ≤ T ∧ 1 ≤ M ∧ ∀ {c x : ℂ} {m i : ℕ} {R r D : ℝ},
      c ∉ attracting → Gap.Shielded c i B → i < m → 0 < r →
      Punctures.Core c R r D H → Schottky.clear c R m → x ∈ Rescaling.marks c m R r →
      dist x c ≤ T*‖critical i c‖^2 ∧
      InjOn ((quad c)^[i]) (ball x (‖critical i c‖^2/M)) := by
  obtain ⟨K,η,k,o,l,v⟩ := Growth.contact_path H
  have u : 1 ≤ K := by linarith only [k]
  let T := Span.scaleCost/η
  have y : 1 ≤ T := (one_le_div o).mpr (l.trans Span.scale_one)
  have q := one_pos.trans_le b
  have p : 0 < η*(1/(2*B)) := by positivity
  have a : η*(1/(2*B)) ≤ 1/(2*B) := mul_le_of_le_one_left (by positivity) l
  have g := one_le_mul_of_one_le_of_one_le u y
  obtain ⟨M,m,f⟩ := Gap.PhaseTube.injective b 1 g p
    (a.trans ((div_le_one (by positivity)).mpr (by linarith only [b])))
  refine ⟨T,M,y,m,?_⟩
  intro c x n i R r D s h t z F V X
  have e : x ≠ c := by
    rintro rfl
    apply LocalSize.no_zero s n
    rw [critical_eq]
    exact marks_zero X (by linarith only [z,F.pos,F.room])
  have j := v z F V X e
  have E := close s t o (j _ p) e
  have W := Gap.PhaseHull.standard s b h
  have d := W.pos
  refine ⟨E,f W s e ?_⟩
  rcases le_total (dist x c) (1/(2*B)*‖critical i c‖^2) with L|L
  · exact near b g a h d rfl L (by positivity)
  exact far u o t j e L E (by positivity)

end PrefixPacking

end
end MandelbrotArea.Periods.Surgery
