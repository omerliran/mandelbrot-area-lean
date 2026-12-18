module

public import MandelbrotArea.ChebyshevStrip
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Two open sets for an orbit near minus one

The sign is read on leaving a central strip, corrected for the parity
of the number of steps. Overlap between the exit bands lets both sets
be open in the plane. On bounded orbits the two tests cannot disagree.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Tip
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P K U V : Set ℂ}

open Expansion

variable {b d : Bool}

public structure Narrow (c : ℂ) : Prop where
  near : |c.re+2| < 1/64
  strip : ∀ x, bounded c x → |x.im| < 1/16

public theorem narrow : ∀ᶠ c in 𝓝 (-2:ℂ), Narrow c := by
  have w : Continuous (fun c : ℂ ↦ |c.re+2|) :=
    (Complex.continuous_re.add continuous_const).abs
  filter_upwards [strip (by norm_num : (0:ℝ) < 1/16),
    (w.tendsto (-2)).eventually_lt_const (show |(-2:ℂ).re+2| < 1/64 by norm_num)]
    with z a v using ⟨v,a⟩

@[expose] public def middle (x : ℂ) := |x.re+1| < 1/8

@[expose] public def outer : Bool → Set ℂ
  | true => {z | 1/16 < z.re+1}
  | false => {z | z.re+1 < -1/16}

@[expose] public def zone (c : ℂ) (b : Bool) : ℕ → Set ℂ
  | 0 => outer b
  | n+1 => {z | middle z ∧ quad c z ∈ zone c (!b) n}

@[expose] public def side (c : ℂ) (b : Bool) := ⋃ j, zone c b j

public lemma open_zone (c : ℂ) (b : Bool) (n : ℕ) : IsOpen (zone c b n) := by
  have w : Continuous (fun c : ℂ ↦ c.re+1) :=
    Complex.continuous_re.add continuous_const
  induction n generalizing b with
  | zero =>
    cases b
    · exact isOpen_lt w continuous_const
    · exact isOpen_lt continuous_const w
  | succ n ih =>
    have f : Continuous (quad c) := continuous_iff_continuousAt.mpr
      fun z ↦ (quad_deriv c z).continuousAt
    exact (isOpen_lt w.abs continuous_const).inter ((ih _).preimage f)

public lemma open_side (c : ℂ) (b : Bool) : IsOpen (side c b) :=
  isOpen_iUnion (open_zone c b)

public lemma outside (t : z ∈ outer b) : z ∈ side c b := mem_iUnion.mpr ⟨0,t⟩

public lemma Narrow.flip (k : Narrow c) (h : bounded c z) (a : middle z)
    (t : z ∈ outer b) : quad c z ∈ outer (!b) := by
  have u := abs_lt.mp k.near
  have w := abs_lt.mp (k.strip z h)
  have v := abs_lt.mp a
  have e : (quad c z).re = z.re^2-z.im^2+c.re := by
    simp [quad,pow_two]
  cases b <;> simp only [outer,Bool.not_true,Bool.not_false,mem_ofPred_eq,e] at t ⊢
  · nlinarith
  · nlinarith

public lemma unique_outer (a : z ∈ outer b) (t : z ∈ outer d) : b = d := by
  cases b <;> cases d <;> simp only [outer,mem_ofPred_eq] at a t <;> first | rfl | linarith

public lemma Narrow.outer_zone (k : Narrow c) (h : bounded c z)
    (a : z ∈ outer b) (t : z ∈ zone c d n) : b = d := by
  induction n generalizing b d z with
  | zero => exact unique_outer a t
  | succ n ih =>
    have e : (!b) = (!d) := ih (h.advance 1) (k.flip h t.1 a) t.2
    simpa using e

public lemma Narrow.unique (k : Narrow c) (h : bounded c z)
    (a : z ∈ zone c b i) (t : z ∈ zone c d j) : b = d := by
  induction i generalizing j b d z with
  | zero => exact k.outer_zone h a t
  | succ i ih =>
    cases j with
    | zero => exact (k.outer_zone h t a).symm
    | succ j =>
      have e : (!b) = (!d) := ih (h.advance 1) a.2 t.2
      simpa using e

public lemma Narrow.separate (k : Narrow c) (h : bounded c z)
    (a : z ∈ side c true) (t : z ∈ side c false) : False := by
  obtain ⟨i,u⟩ := mem_iUnion.mp a
  obtain ⟨j,w⟩ := mem_iUnion.mp t
  cases k.unique h u w

end
end MandelbrotArea.Periods.Renorm.Tip
