module

public import MandelbrotArea.SurgeryProductPathReady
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
# A common obstruction measured against all roots through the final time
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

public structure Pattern (c : ℂ) (n b i j : ℕ) (A H C : ℝ) : Prop where
  early : 2*i+j < b
  close : ∀ y ∈ zeros c n,
    dist (critical i c) (critical b c) ≤ C*(dist y c*‖dyn c b‖)
  small : ∀ y ∈ zeros c n,
    A*(‖critical j c‖^2*‖dyn c i‖) < dist y c*‖dyn c b‖
  after : ∀ m ≤ b, NearRecord c n m H C → i+j+m < b

@[expose] public def Failure (c : ℂ) (n b L : ℕ) (A H C : ℝ) :=
  ∃ i j, i+j < L ∧ Pattern c n b i j A H C

public lemma Pattern.low (h : Pattern c n p i j A H C) (u : m ≤ p)
    (l : Visits.Low c H m) : i+j+m < p :=
  h.after _ u (fun _ t _ ↦ l _ t)

public lemma Pattern.witness (h : Pattern c n p i j A H C) (l : p ≤ n) :
    LocalProduct.Witness c p i j A C := by
  have e := h.early
  have u : zeros c p ⊆ zeros c n := by
    rintro y ⟨j,q,f⟩
    exact ⟨_,q.trans l,f⟩
  exact ⟨by omega,fun _ m ↦ h.close _ (u m),fun _ m ↦ h.small _ (u m)⟩

public theorem blocked (s : c ∉ attracting) (k : 1 ≤ K) (v : 0 < d)
    (b : ResidualProduct.Budget c n K d) (a : H*Span.scaleCost ≤ A)
    (u : 1 ≤ T) (w : 2 ≤ H) (l : p ≤ n)
    (r : Reach c d (1/(A*K)) T (q+1) m) (e : m ≤ p)
    (f : ¬ Reach c d (1/(A*K)) T (q+2) p) :
    Failure c n p (p-m) A H ((T+2*T)*K) := by
  have t := one_pos.trans_le u
  have o := one_pos.trans_le k
  have B : ResidualProduct.Budget c p K d := by
    rintro y ⟨i,g,J⟩
    exact b _ ⟨i,g.trans l,J⟩
  have y : Span.scaleCost ≤ A := (le_mul_of_one_le_left
    (zero_le_one.trans Span.scale_one) (by linarith only [w] : 1 ≤ H)).trans a
  obtain ⟨z,S,Z,G⟩ := latest r e
  have W := G _ e r
  obtain ⟨i,j,h,R,D,F⟩ := ResidualProduct.drop s k v B y t w S
    (fun J ↦ f (Reach.step Z S J))
  have Y := G i (by omega) (ready s k v b (by omega) w a R q)
  have J (y) (g : y ∈ zeros c n) (l : ℕ) :
      (T+2*T)*(d*‖dyn c l‖) ≤ (T+2*T)*K*(dist y c*‖dyn c l‖) := by
    rw [mul_assoc (T+2*T) K,← mul_assoc K]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (b y g) (norm_nonneg _)) (by positivity)
  refine ⟨i,j,by omega,by omega,fun y g ↦ D.trans (J _ g _),?_,?_⟩
  · intro y g
    apply lt_of_mul_lt_mul_left _ o.le
    linarith only [F,mul_le_mul_of_nonneg_right (b y g) (norm_nonneg (dyn c p))]
  intro x L E
  have Q : Record c x d H T := by
    intro l a' t'
    apply E _ a'
    intro y g
    exact t'.trans ((mul_le_mul_of_nonneg_right
      (by linarith only [t] : T ≤ T+2*T) (by positivity)).trans (J _ g _))
  have := G _ L (ready s k v b (L.trans l) w a Q q)
  omega

end ProductPath

end
end MandelbrotArea.Periods.Surgery
