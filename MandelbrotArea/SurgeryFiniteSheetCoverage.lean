module

public import MandelbrotArea.SurgeryFiniteSheetBunch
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
# Coverage with mixed periods and any number of moving precritical branches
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


public theorem obstruction (s : c ∈ exceptional) (w : ¬Ample c) (a : 1 ≤ A) (b : 1 ≤ B)
    (e : 0 < δ) (t : δ ≤ 1) (q : ℕ) :
    ∀ᶠ p in atTop, ∀ (H : ↑components) (m : ℕ), period H = p →
      Low c A (p+m) → Shield c H m B → ¬Cloud c H m δ q := by
  obtain ⟨M,d,k⟩ := period_bound q e t (one_pos.trans_le a) b
  obtain ⟨K,z,u⟩ := Cascade.root a e
  obtain ⟨n,h⟩ := count q e t b z
  obtain ⟨C,v,y⟩ := equal_estimate n (show 0 < δ/4 by positivity) d
  obtain ⟨N,o⟩ := eventually_atTop.1 (u s w)
  filter_upwards [eventually_ge_atTop (N+2),Parabola.obstruction s.2 v w] with p r j
  rintro H m rfl g f T
  have X := o (period H-1) (by omega) (T.first.gain s.2 e (by omega))
  rw [Nat.sub_add_cancel (period_pos H)] at X
  obtain ⟨x,E,D⟩ := X m g
  have Z := y s.2 (T.bunch s.2 e (h s.2 T f E D.le)) (k s.2 T f g)
  have l : Cluster.Nearest c (period H) H :=
    ⟨le_rfl,fun _ b ↦ T.nearest.2 _ (b.trans (Nat.le_add_right _ _))⟩
  exact (j H l).not_ge (Z.trans (le_mul_of_one_le_right v.le (Crowd.times_one l.1)))

public theorem coverage (s : c ∈ exceptional) (a : 1 ≤ A) (b : 1 ≤ B)
    (e : 0 < δ) (t : δ ≤ 1) (q : ℕ)
    (u : ∃ᶠ p in atTop, ∃ (H : ↑components) (m : ℕ), period H = p ∧
      Low c A (p+m) ∧ Shield c H m B ∧ Cloud c H m δ q) : Ample c := by
  by_contra w
  obtain ⟨p,⟨H,m,l,f,g,k⟩,v⟩ := (u.and_eventually (obstruction s w a b e t q)).exists
  exact v H m l f g k

end FiniteSheet

end
end MandelbrotArea.Periods.Surgery
