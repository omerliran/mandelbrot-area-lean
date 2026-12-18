module

public import MandelbrotArea.SurgeryProductPathFailure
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
# Every tested fraction reaches the endpoint or contains an interval of failures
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

/-- Every integer endpoint from the prescribed fraction of the interval
through its right endpoint has an obstruction no longer than its own
distance from the start. -/
@[expose] public def Plateau (c : ℂ) (n a L N : ℕ) (A H C : ℝ) :=
  a+L < n ∧ ∀ b, a < b → b ≤ a+L → L ≤ N*(b-a) →
    Failure c n b (b-a) A H C

public lemma Failure.widen {L M : ℕ} (h : Failure c n p L A H C) (u : L ≤ M) :
    Failure c n p M A H C := by
  obtain ⟨i,j,l,g⟩ := h
  exact ⟨i,j,l.trans_le u,g⟩

variable {L N : ℕ}

public theorem traverse (s : c ∉ attracting) (k : 1 ≤ K) (v : 0 < d)
    (b : ResidualProduct.Budget c n K d) (a : H*Span.scaleCost ≤ A)
    (u : 1 ≤ T) (w : 2 ≤ H)
    (e : ¬ Failure c n n L A H ((T+2*T)*K))
    (g : ∀ z, m ≤ z → ¬ Plateau c n z L N A H ((T+2*T)*K))
    (l : m ≤ n) (h : N*(n-m) ≤ q*L)
    (r : Reach c d (1/(A*K)) T (i+1) m) :
    Reach c d (1/(A*K)) T (i+q+2) n := by
  induction q generalizing m i with
  | zero =>
    by_cases j : m+L < n
    · exfalso
      apply g m le_rfl
      refine ⟨j,?_⟩
      intro z y x t
      rw [Nat.zero_mul] at h
      have f := Nat.mul_le_mul_left N (show z-m ≤ n-m by omega)
      omega
    by_contra f
    exact e ((blocked s k v b a u w le_rfl r l f).widen (by omega))
  | succ q ih =>
    by_cases j : m+L < n
    · have z := g m le_rfl
      unfold Plateau at z
      push Not at z
      obtain ⟨x,y,p,t,F⟩ := z j
      have U : Reach c d (1/(A*K)) T (i+1+1) x := by
        by_contra f
        exact F (blocked s k v b a u w (by omega) r y.le f)
      have Y : N*(n-x) ≤ q*L := by
        rw [show n-m=(n-x)+(x-m) by omega,Nat.mul_add,Nat.succ_mul] at h
        omega
      rw [show i+(q+1)+2=i+1+q+2 by omega]
      exact ih (fun z l ↦ g _ (y.le.trans l)) (by omega) Y U
    have Y : Reach c d (1/(A*K)) T (i+2) n := by
      by_contra f
      exact e ((blocked s k v b a u w le_rfl r l f).widen (by omega))
    exact Y.more (by omega)

end ProductPath

end
end MandelbrotArea.Periods.Surgery
