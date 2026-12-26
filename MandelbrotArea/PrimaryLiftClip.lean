module

public import MandelbrotArea.PrimaryLiftMarked
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Two marked tails and a compact middle path
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}

/-- Keep the ends of the middle subpath fixed outside the chosen interval. -/
@[expose] public def clip (t u : I) : C(I,I) :=
  ⟨fun y => max t (min y u),continuous_const.max (continuous_id'.min continuous_const)⟩

public lemma clip_zero (t u : I) : clip t u 0 = t :=
  max_eq_left ((min_le_left _ _).trans (show (0:I) ≤ t from bot_le))

public lemma clip_one (p : t ≤ u) : clip t u 1 = u := by
  change max t (min 1 u) = u
  rw [min_eq_right (show u ≤ (1:I) from le_top),max_eq_right p]

public lemma clip_eq {v : I} (p : t ≤ v) (q : v ≤ u) : clip t u v = v := by
  change max t (min v u) = v
  rw [min_eq_left q,max_eq_right p]

public lemma clip_mem (p : t ≤ u) (v : I) : clip t u v ∈ Icc t u :=
  ⟨le_max_left _ _,max_le p (min_le_right _ _)⟩

/-- Both endpoints of a horizontal path have marked labels.
At each end we keep a connected tail in a specified physical disk. -/
public structure Tails (m : ℕ) (c : ℂ) (ψ φ : ℂ → ℂ) (s : ℝ)
    (G : ℕ → ℂ → ℂ) (γ : C(I,ℂ)) (t u : I) (d : ℕ → ℕ) : Prop where
  left : ∀ i ≤ m, γ 0 = (quad c)^[i] 0 → MapsTo γ (Iic t) (piece m c ψ φ s G i (d i))
  right : ∀ i ≤ m, γ 1 = (quad c)^[i] 0 → MapsTo γ (Ici u) (piece m c ψ φ s G i (d i))

public structure Ready (m : ℕ) (c : ℂ) (ψ φ : ℂ → ℂ) (s : ℝ)
    (G : ℕ → ℂ → ℂ) (γ : C(I,ℂ)) (t u : I) : Prop where
  order : t ≤ u
  tails : Tails m c ψ φ s G γ t u (fun _ => 0)
  middle : ∀ v, (γ.comp (clip t u)) v ∉ cores m c ψ φ s G

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
