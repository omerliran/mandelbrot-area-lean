module

public import MandelbrotArea.SurgeryLocalProductFamily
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
# Localized product assumptions along a critical trajectory
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace LocalProduct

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

public structure LocalSite (c x z y : ℂ) (n : ℕ) (K d M T : ℝ) : Prop where
  outside : c ∉ attracting
  large : 1 ≤ K
  pos : 0 < d
  span : dist x z ≤ K*d
  roots : ∀ y, Earlier c n y → d ≤ dist z y
  slope : 0 < M
  base : M ≤ ‖deriv ((quad c)^[n]) x‖
  target : dist ((quad c)^[n] z) y + d*M ≤ T
  floor : Allowed c y n (d*M) T

namespace LocalSite
variable (h₀ : LocalSite c x z y n K d M T)
include h₀

/-- The bridge to the earlier displacement estimate only needs a positive
common lower bound, so its size may depend on the whole finite orbit. -/
public lemma underlying : ∃ m, InnerBridge.Site c x z n K d m := by
  have e := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n)
  obtain ⟨i,_,a⟩ := (Finset.range (n+1)).exists_min_image (fun i ↦ ‖dyn c i‖) e
  obtain ⟨k,_,b⟩ := (Finset.range (n+1)).exists_min_image (fun i ↦ ‖critical i c‖^2) e
  have j := mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero h₀.outside k)))
    (norm_pos_iff.mpr (no_short_of_out h₀.outside i).nonzero)
  refine ⟨min M (‖critical k c‖^2*‖dyn c i‖/d),h₀.large,h₀.pos,h₀.span,h₀.roots,
    lt_min h₀.slope (div_pos j h₀.pos),(min_le_left _ _).trans h₀.base,?_⟩
  intro l m h
  apply ((le_div_iff₀' h₀.pos).mp (min_le_right _ _)).trans
  exact mul_le_mul (b _ (Finset.mem_range.mpr (by omega)))
    (a _ (Finset.mem_range.mpr (by omega))) (norm_nonneg _) (sq_nonneg _)

public lemma near (a : dist (critical i c) ((quad c)^[n] z) < d*M/2) :
    dist (critical i c) y + d*M/2 ≤ T := by
  linarith only [a,h₀.target,dist_triangle (critical i c) ((quad c)^[n] z) y]

end LocalSite

end LocalProduct

end
end MandelbrotArea.Periods.Surgery
