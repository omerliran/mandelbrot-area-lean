module

public import MandelbrotArea.SurgeryYoungerAvoid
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
# A last step derivative bound using just the earlier univalent disk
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


public lemma last_value (s : c ∉ attracting) (e : 0 < η) (a : η ≤ 1)
    (l : 0 < d) (o : 0 < ι) (b : ClearDisk c m (ι*d))
    (u : z ∈ Tube c {y | Earlier c (m+1) y} 1 η d) :
    Growth.cut 1 η ι * d ≤ ‖(quad c)^[m] z‖^2 := by
  let r := Real.sqrt (ι*d/(128*32^2))
  have p : 0 < r := by unfold r; positivity
  have j : r^2 = ι*d/(128*32^2) := Real.sq_sqrt (by positivity)
  have f (k) (w : k < m+1) : 32*r ≤ ‖critical k c‖ := by
    have v := Nat.le_of_lt_succ w
    have q := radius_floor b.pos (no_short_of_out s (m+1) (k+1) w)
      (b.injective v) (b.avoids k v)
    by_contra! v
    linarith only [q,j,pow_lt_pow_left₀ v (norm_nonneg _) (by decide : 2 ≠ 0)]
  apply le_trans _ (pow_le_pow_left₀ (by positivity)
    (earlier_lower e a l u p f (Nat.lt_succ_self m)) 2)
  rw [mul_pow,j,Growth.cut]
  exact le_of_eq (by ring)

public lemma shorter (u : z ∈ Tube c {y | Earlier c (m+1) y} 1 η d) :
    z ∈ Tube c {y | Earlier c m y} 1 η d := by
  refine ⟨u.1,fun y h ↦ ?_⟩
  obtain ⟨i,j,e⟩ := h
  exact u.2 y ⟨i,j.trans (Nat.lt_succ_self _),e⟩

public lemma derivative_step (c z : ℂ) (m : ℕ) :
    ‖deriv ((quad c)^[m+1]) z‖ =
      2 * ‖(quad c)^[m] z‖ * ‖deriv ((quad c)^[m]) z‖ := by
  rw [(state c z _).2.deriv,(state c z _).2.deriv]
  simp only [orbit,(state c z m).1,norm_mul,Complex.norm_two]

end Younger

end
end MandelbrotArea.Periods.Surgery
