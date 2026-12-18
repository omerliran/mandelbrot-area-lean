module

public import MandelbrotArea.RecordTriangle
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
# Products indexed by an interior minimum and the next lower values
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Records
variable {n j l m r : ℕ} {X U V : ℕ → ℝ}

/-- Outside both ends there is a lower value, unless the left end is the
initial time. A minimum of such an interval separates two more intervals
of the same kind. -/
public structure Section (X : ℕ → ℝ) (l r : ℕ) : Prop where
  left : l = 0 ∨ ∀ i, l ≤ i → i < r → X (l-1) ≤ X i
  right : ∀ i, l ≤ i → i < r → X r ≤ X i

public structure Minimum (X : ℕ → ℝ) (l i r : ℕ) : Prop extends Section X l r where
  start : l ≤ i
  stop : i < r
  value : ∀ j, l ≤ j → j < r → X i ≤ X j

public lemma Section.minimizer (h : Section X l r) (p : l < r) :
    ∃ i, Minimum X l i r := by
  have e : (Finset.Ico l r).Nonempty := ⟨l,Finset.mem_Ico.mpr ⟨le_rfl,p⟩⟩
  obtain ⟨i,b,g⟩ := Finset.exists_min_image _ X e
  obtain ⟨m,n⟩ := Finset.mem_Ico.mp b
  exact ⟨i,h,m,n,fun _ u v ↦ g _ (Finset.mem_Ico.mpr ⟨u,v⟩)⟩

public lemma Minimum.before (h : Minimum X l i r) : Section X l i := by
  refine ⟨h.left.imp_right fun b j e v ↦ b j e (v.trans h.stop),?_⟩
  exact fun _ k u ↦ h.value _ k (u.trans h.stop)

public lemma Minimum.after (h : Minimum X l i r) : Section X (i+1) r := by
  have l := h.start
  exact ⟨.inr (fun j k e ↦ h.value _ (by omega) e),
    fun j k e ↦ h.right _ (by omega) e⟩

public lemma Step.after (h : Step X l r) : Section X (l+1) r :=
  ⟨.inr fun _ e u ↦ h.gap _ e u,fun _ _ u ↦ (h.right _ u).le⟩

/-- Select the minimum in each subinterval. Each ordered pair is covered
exactly once by the first selected minimum between its two endpoints. -/
public theorem nonneg {l r : ℕ} (h : ∀ l i r, r ≤ n → Minimum X l i r →
    0 ≤ total U l (i+1) * total V i r)
    (u : r ≤ n) (p : Section X l r) : 0 ≤ triangle U V l r := by
  by_cases d : l < r
  · obtain ⟨i,w⟩ := p.minimizer d
    have e := w.start
    have g := w.stop
    rw [split e g]
    exact add_nonneg (add_nonneg (nonneg h (g.le.trans u) w.before)
      (nonneg h u w.after)) (h _ _ _ u w)
  simp [triangle,total,Finset.Ico_eq_empty d]
termination_by r-l
decreasing_by all_goals omega

public theorem mass_nonneg (s : r ≤ n) (p : Step X l r)
    (h : ∀ l i r, r ≤ n → Minimum X l i r →
      0 ≤ total (forward q t) l (i+1) * total (reverse q t) i r) :
    0 ≤ mass q t l r := by
  rw [mass_split p.lt,← front]
  have o : Minimum X 0 l r := by
    refine ⟨⟨.inl rfl,fun _ _ u ↦ (p.right _ u).le⟩,Nat.zero_le _,p.lt,?_⟩
    intro j _ v
    rcases lt_trichotomy j l with y|rfl|y
    · exact (p.left _ y).le
    · exact le_rfl
    exact p.gap _ y v
  exact add_nonneg (nonneg h s p.after) (h _ _ _ s o)

end Records

end
end MandelbrotArea.Rigidity.Segment
