module

public import MandelbrotArea.SurgeryProductPathAdvance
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
# A bounded number of arbitrary product-tested blocks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductPath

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
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct

/-- A partition into at most q blocks. Each block tests products of
combined length strictly below its own length, centered at its last value. -/
public inductive Reach (c : ℂ) (d σ T : ℝ) : ℕ → ℕ → Prop
  | start : Reach c d σ T 0 0
  | step {q m n : ℕ} : Reach c d σ T q m → m ≤ n → Gate c m n d σ T → Reach c d σ T (q+1) n

public lemma Gate.shrink (h : Gate c m n d σ T) (p : 0 < d) (t : C ≤ T) :
    Gate c m n d σ C :=
  fun _ _ u w ↦ h _ _ u (w.trans (mul_le_mul_of_nonneg_right t (by positivity)))

public lemma Reach.shrink (h : Reach c d σ T q n) (p : 0 < d) (t : C ≤ T) :
    Reach c d σ C q n := by
  induction h with
  | start => exact .start
  | step _ w g ih => exact .step ih w (g.shrink p t)

public lemma Reach.more (h : Reach c d σ T q n) (u : q ≤ m) :
    Reach c d σ T m n := by
  induction m,u using Nat.le_induction with
  | base => exact h
  | succ _ _ ih =>
    exact .step ih le_rfl (fun _ _ j ↦ by omega)

public theorem transport (K : ℝ) (p : 0 < η) (v : η ≤ 1) (o : 0 < σ) (q : ℕ) :
    ∃ T α ε : ℝ, 1 ≤ T ∧ 0 < α ∧ α ≤ η ∧ 0 < ε ∧
      ∀ {c : ℂ} {d : ℝ} {m n : ℕ}, c ∉ attracting → m ≤ n → 0 < d →
        c ∈ lane c n K η d → Reach c d σ T q m → Station c n m K η d α ε := by
  induction q with
  | zero =>
    refine ⟨1,η,1,le_rfl,p,le_rfl,one_pos,?_⟩
    intro c d m n s l u e h
    cases h
    exact fun _ _ ↦ injOn_id _
  | succ q ih =>
    obtain ⟨T,ι,ε,u,r,h,a,F⟩ := ih
    obtain ⟨H,α,δ,g,i,l,f,V⟩ := advance K r a h v o
    refine ⟨max T H,α,δ,u.trans (le_max_left _ _),i,l,f,?_⟩
    intro c d m n s j P e b
    cases b with
    | @step q z _ J L X =>
      obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le' L
      exact V s j P e (F s (L.trans j) P e (J.shrink P (le_max_left _ _)))
        (X.shrink P (le_max_right _ _))

end ProductPath

end
end MandelbrotArea.Periods.Surgery
