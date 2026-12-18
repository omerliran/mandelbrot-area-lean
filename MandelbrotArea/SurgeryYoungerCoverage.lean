module

public import MandelbrotArea.SurgeryYoungerNearby
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Coverage from a low derivative lag at a nearest young period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Younger

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}


public theorem obstruction (s : c ∈ exceptional) (w : ¬Ample c) (a : 1 ≤ A) (e : 0 < δ) :
    ∀ᶠ p in atTop, ∀ (H : ↑components) (m : ℕ), period H = p →
      Cluster.Nearest c p H → m < p → Low c A m → Low c A (p+m) →
      ¬Only c H δ m := by
  obtain ⟨B,b,k⟩ := period_bound e a (one_pos.trans_le a)
  obtain ⟨K,t,u⟩ := nearby a e b
  obtain ⟨q,h⟩ := tight e t
  obtain ⟨C,v,y⟩ := equal_estimate q (show 0 < δ/4 by positivity) b
  obtain ⟨N,o⟩ := eventually_atTop.1 (u s w)
  filter_upwards [eventually_ge_atTop (N+2),Parabola.obstruction s.2 v w] with p r d
  rintro H m rfl j l f g T
  have z := k s.2 T l f (comparison g)
  have X := o (period H-1) (by omega) (T.gain s.2 e (by omega))
  rw [Nat.sub_add_cancel (period_pos H)] at X
  obtain ⟨x,E,D⟩ := X z m f g
  have Z := y s.2 (h s.2 T j l E D.le) z
  exact (d H j).not_ge (Z.trans (le_mul_of_one_le_right v.le (Crowd.times_one j.1)))

public theorem coverage (s : c ∈ exceptional) (a : 1 ≤ A) (e : 0 < δ)
    (w : ∃ᶠ p in atTop, ∃ (H : ↑components) (m : ℕ), period H = p ∧
      Cluster.Nearest c p H ∧ m < p ∧ Low c A m ∧ Low c A (p+m) ∧
        Only c H δ m) : Ample c := by
  by_contra n
  obtain ⟨p,⟨H,m,v,j,l,f,g,T⟩,b⟩ := (w.and_eventually (obstruction s n a e)).exists
  exact b H m v j l f g T

end Younger

end
end MandelbrotArea.Periods.Surgery
