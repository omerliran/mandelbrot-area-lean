module

public import MandelbrotArea.SurgeryLast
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
# Local changes of coordinates with overlap and multiplicity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

open Distortion

variable {p : Run c R τ L} {s₁ : ℕ → Sheets}

/-- The first alternative covers where the parameter equation has a
direct distortion bound. Elsewhere a last patch has to be supplied. -/
@[expose] public def Modified (p : Run c R τ L) (s : ℕ → Sheets) (h : ℂ ≃ₜ ℂ)
    (r B : ℝ) :=
  ∀ᵐ x ∂volume.restrict (band r),
    (∃ (F : ℂ × ℂ → ℂ) (a : ℂ), Mark h x F a ∧ Dilatation (slice F (h x) x) B) ∨
    ∃ j ∈ p.cuts.indices, Last (s j) h x (price c R τ j)

public lemma Modified.slices (q : Modified p s₁ h r B) (b : 0 ≤ B) :
    Slices h r (p.cuts.charge c R τ B (fun j ↦ (s₁ j).density)) := by
  filter_upwards [q] with x e
  have l (j : ℕ) : 0 ≤ price c R τ j * (s₁ j).density x :=
    mul_nonneg (price_nonneg p.first.pos p.first.rate) ((s₁ j).nonneg x)
  rcases e with ⟨F,a,d,t⟩|⟨j,m,u⟩
  · exact ⟨_,_,d,t.mono (le_add_of_nonneg_right
      (Finset.sum_nonneg (fun j _ ↦ l j)))⟩
  obtain ⟨F,a,d,t⟩ := u.bound (price_nonneg p.first.pos p.first.rate)
  exact ⟨_,_,d,t.mono (le_trans (Finset.single_le_sum (fun j _ ↦ l j) m)
    (le_add_of_nonneg_left b))⟩

public theorem Modified.realized (q : Modified p s₁ h r B) (b : 0 ≤ B)
    (g : Placement h c V r) (u : ∀ j ∈ p.cuts.indices,
      (s₁ j).cost ≤ A*(p.cuts.data j).margin^2) :
    p.realized V r B A :=
  ⟨_,_,g,q.slices b,fun j m ↦ ((s₁ j).estimate r).mono (u j m)⟩

public theorem Modified.chart (q : Modified p s₁ h r B) (b : 0 ≤ B)
    (g : Placement h c V r) (u : ∀ j ∈ p.cuts.indices,
      (s₁ j).cost ≤ A*(p.cuts.data j).margin^2)
    (d : Budget C) (a : 0 ≤ A) :
    Distortion.Chart c V r (16 * π * B + A * (512*(C+1048576))) :=
  Run.chart (q.realized b g u) d b a

/-- Explicit accounting when each active sheet lands in a disk.
Only the sum of squared radii after scaling by the inverse derivative
bounds enters, so the number of sheets need not be uniformly bounded. -/
public theorem Sheets.disks (s : Sheets) (y : ℕ → ℂ) (t : ℕ → ℝ)
    (e : ∀ k ∈ s.labels, 0 ≤ t k)
    (v : ∀ k ∈ s.labels, MapsTo (s.branch k).φ (s.branch k).U (ball (y k) (t k)))
    (p : ∑ k ∈ s.labels, ((s.branch k).s*t k)^2 ≤ M) :
    s.cost ≤ M*π := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p Real.pi_pos.le)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k m ↦ (s.branch k).disk_bound _ (v k m) (e k m)

/-- The size condition with a uniform sheet count, in a dimensionless form. -/
public theorem Sheets.uniform (s : Sheets) (y : ℕ → ℂ) (t : ℕ → ℝ)
    (e : ∀ k ∈ s.labels, 0 ≤ t k)
    (v : ∀ k ∈ s.labels, MapsTo (s.branch k).φ (s.branch k).U (ball (y k) (t k)))
    (p : ∀ k ∈ s.labels, (s.branch k).s*t k ≤ A*δ)
    (u : s.labels.card ≤ m) :
    s.cost ≤ ((m:ℝ) * A^2 * π)*δ^2 := by
  have b : (s.labels.card:ℝ) ≤ m := by exact_mod_cast u
  refine (s.disks y t e v (M:=m*(A*δ)^2) ?_).trans_eq (by ring)
  refine le_trans (Finset.sum_le_sum (fun k h ↦ pow_le_pow_left₀
    (mul_nonneg (s.branch k).nonneg (e k h)) (p k h) 2)) ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right b (sq_nonneg _)

end
end MandelbrotArea.Periods.Surgery
