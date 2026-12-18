module

public import MandelbrotArea.SurgeryResidualProductDrop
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
# One common product obstruction to all long prefixes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ResidualProduct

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

@[expose] public def NearRecord (c : ℂ) (n m : ℕ) (A T : ℝ) :=
  ∀ i ≤ m, (∀ y ∈ zeros c n,
      dist (critical i c) (critical m c) ≤ T*(dist y c*‖dyn c m‖)) →
    ‖dyn c m‖ ≤ A*‖dyn c i‖

public structure Short (c : ℂ) (n i j : ℕ) (A H C : ℝ) : Prop where
  witness : LocalProduct.Witness c n i j A C
  early : 2*i+j < n
  after : ∀ m ≤ n, NearRecord c n m H C → i+j+m < n

public lemma Short.low (h : Short c n i j A H C) (l : m ≤ n)
    (z : Visits.Low c H m) : i+j+m < n :=
  h.after _ l (fun _ p _ ↦ z _ p)

public theorem short (s : c ∉ attracting) (k : 1 ≤ K) (p : 0 < d)
    (b : Budget c n K d) (a : Span.scaleCost ≤ A) (u : 1 ≤ T) (v : 1 ≤ C) (w : 2 ≤ H)
    (h : ∀ m ≤ n, Record c m d H T →
      ¬ Allowed c (critical n c) (n-m) (1/(A*K)*d*‖dyn c n‖) (C*(d*‖dyn c n‖))) :
    ∃ i j, Short c n i j A H ((C+2*T)*K) := by
  have t := one_pos.trans_le u
  have o := one_pos.trans_le k
  have r := one_pos.trans_le v
  obtain ⟨m,l,M,Y⟩ := last p t w c n
  obtain ⟨i,j,q,R,D,F⟩ := drop s k p b a t w l (h m l M)
  have Z := Y i (by omega) R
  have J (y) (e : y ∈ zeros c n) (l : ℕ) :
      (C+2*T)*(d*‖dyn c l‖) ≤ (C+2*T)*K*(dist y c*‖dyn c l‖) := by
    rw [mul_assoc (C+2*T) K,← mul_assoc K]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (b y e) (norm_nonneg _)) (by positivity)
  refine ⟨i,j,⟨by omega,fun y e ↦ D.trans (J _ e _),?_⟩,by omega,?_⟩
  · intro y e
    apply lt_of_mul_lt_mul_left _ o.le
    linarith only [F,mul_le_mul_of_nonneg_right (b y e) (norm_nonneg (dyn c n))]
  intro x z E
  have L : Record c x d H T := by
    intro l a' t'
    apply E _ a'
    intro y e
    exact t'.trans ((mul_le_mul_of_nonneg_right
      (by linarith only [r,t] : T ≤ C+2*T) (by positivity)).trans (J _ e _))
  have := Y _ z L
  omega

end ResidualProduct

end
end MandelbrotArea.Periods.Surgery
