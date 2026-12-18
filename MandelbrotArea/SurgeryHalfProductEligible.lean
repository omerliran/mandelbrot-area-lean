module

public import MandelbrotArea.SurgeryHalfProductWindow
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
# Prefix records and additional lengths formed from a pair of indices
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace HalfProduct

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
open ProductPath

@[expose] public def Eligible (c : ℂ) (b : ℕ) (d K H T B : ℝ) :=
  Record c b d H T ∨ ∃ h i j, b = i+(h+1) ∧ Record c h d H T ∧
    ‖critical h c‖ ≤ cost T K*‖critical j c‖ ∧ d*‖dyn c h‖ ≤ 128*K*‖critical j c‖ ∧
    Wide c i j B

public theorem station (J : ℝ) (k : 1 ≤ K) (p : 0 < η) (v : η ≤ 1) (w : 2 ≤ H) :
    ∃ T B α ε : ℝ, 1 ≤ T ∧ 1 ≤ B ∧ 0 < α ∧ α ≤ η ∧ 0 < ε ∧
      ∀ {c : ℂ} {n m : ℕ} {d : ℝ}, c ∉ attracting → 0 < d → c ∈ lane c n J η d →
        ResidualProduct.Budget c n K d → m ≤ n → Eligible c m d K H T B →
        Station c n m J η d α ε := by
  have L := one_pos.trans_le k
  have Y : 0 < H := by linarith only [w]
  have D := one_pos.trans_le Span.scale_one
  have f : 0 < 1/(H*Span.scaleCost*K) := by positivity
  obtain ⟨T,ι,ε,t,o,q,u,G⟩ := ProductPath.transport J p v f 1
  obtain ⟨C,γ,a,l,F⟩ := ProductPath.legs J o u q
  have Q := one_pos.trans_le a
  have j : small ι C ≤ ι := (min_le_left _ _).trans (by linarith only [o])
  refine ⟨T,50000*size T C K,small ι C,min ε γ,t,
    by linarith only [size_one t a k],by unfold small; positivity,j.trans q,lt_min u l,?_⟩
  intro c n m d s z X b E r
  have U (h) (e : h ≤ n) (Z : Record c h d H T) :=
    G s e z X (ready s k z b e w le_rfl Z 0)
  intro x path
  rcases r with y|⟨h,i,j',rfl,y,I,V,A⟩
  · exact (U _ E y _ (path.enlarge (mul_le_mul_of_nonneg_right
      (min_le_left _ _) z.le))).mono (ball_subset_ball (mul_le_mul_of_nonneg_right j z.le))
  have h' : h ≤ n := by omega
  have Z := F (by omega : 1+h ≤ n) z X (U _ h' y)
    (path.enlarge (mul_le_mul_of_nonneg_right (min_le_right _ _) z.le))
  exact extend s k z t o (q.trans v) a Z I V A

end HalfProduct

end
end MandelbrotArea.Periods.Surgery
