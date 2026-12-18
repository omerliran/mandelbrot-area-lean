module

public import MandelbrotArea.RecordSections
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Tests on increments between successive minima
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Records
variable {n j l m r : ℕ} {X U V : ℕ → ℝ}

@[expose] public def total (X : ℕ → ℝ) (l r : ℕ) :=
  ∑ i ∈ Finset.Ico l r, X i

@[expose] public def mass (q : ℕ) (t : ℝ) (l r : ℕ) :=
  total (fun i ↦ price q i t) l r

@[expose] public def moment (q : ℕ) (t : ℝ) (l r : ℕ) :=
  total (fun i ↦ price q i t * prefixD q i t) l r

public lemma mass_eq (u : l ≤ r) :
    mass q t l r = priceSum q r t - priceSum q l t := by
  rw [mass,total,Finset.sum_Ico_eq_sub _ u,priceSum,priceSum]

public lemma moment_eq (u : l ≤ r) :
    moment q t l r = weightedSum q r t - weightedSum q l t := by
  rw [moment,total,Finset.sum_Ico_eq_sub _ u,weightedSum,weightedSum]

public lemma change (u : l ≤ r) :
    (2*priceSum q r t - weightedSum q r t/prefixD q n t) -
      (2*priceSum q l t - weightedSum q l t/prefixD q n t) =
      2*mass q t l r - moment q t l r/prefixD q n t := by
  rw [mass_eq u,moment_eq u]
  ring

/-- The signed second inequality uses the full-period sum only once. -/
@[expose] public def Good (q n : ℕ) (t : ℝ) (l r : ℕ) :=
  0 ≤ mass q t l r ∧ (0 < D q n t * prefixD q n t →
    moment q t l r/prefixD q n t ≤ 2*mass q t l r)

public theorem ordered (h : Low X n)
    (v : ∀ l r, r ≤ n → Step X l r → Good q n t l r) :
    Nonnegative q n t := by
  constructor
  · have s := pieces (Y := fun i ↦ priceSum q i t) h (by
      intro l r d e
      exact sub_nonneg.mp (by rw [← mass_eq e.lt.le]; exact (v l r d e).1))
    simpa [priceSum] using s
  intro p
  have s := pieces (Y := fun i ↦ 2*priceSum q i t - weightedSum q i t / prefixD q n t) h (by
    intro l r d e
    rw [← sub_nonneg,change e.lt.le]
    exact sub_nonneg.mpr ((v l r d e).2 p))
  simpa [priceSum,weightedSum,remainder] using s

public theorem test (w : Row c q)
    (v : ∀ l r, r < q → Step (tags q w.record.root) l r →
      ∀ t ∈ Ioo c w.record.root, Good q (q-1) t l r) :
    Ordered w := by
  intro t b
  exact ordered (end_low w (right_mem_Icc.mpr w.record.leg.lt.le))
    (fun l r y k ↦ v l r (by have := w.pos; omega) k _ b)

public theorem sufficient (p : ∃ᶠ q in atTop, ∃ w : Row c q,
    ∀ l r, r < q → Step (tags q w.record.root) l r →
      ∀ t ∈ Ioo c w.record.root, Good q (q-1) t l r) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) :=
  signed_coverage (p.mono fun _ ⟨w,h⟩ ↦ ⟨w,test w h⟩)

end Records

end
end MandelbrotArea.Rigidity.Segment
