module

public import MandelbrotArea.SurgeryHalfProductReturn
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
# Univalent extension past a mixed product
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

@[expose] public def Wide (c : ℂ) (i j : ℕ) (B : ℝ) :=
  Allowed c (critical i c) i (B*(‖critical j c‖^2*‖dyn c i‖)) (B*(‖critical j c‖^2*‖dyn c i‖))

public theorem Wide.inj (s : c ∉ attracting) (p : 0 < B) (h : Wide c i j (50000*B)) :
    InjOn ((quad c)^[i]) (ball c (B*‖critical j c‖^2)) := by
  have q := norm_pos_iff.mpr (no_short_of_out s i).nonzero
  have v := norm_pos_iff.mpr (LocalSize.no_zero s j)
  have k : 0 < B*(‖critical j c‖^2*‖dyn c i‖) := by positivity
  let R := 4*(B*‖critical j c‖^2)*‖dyn c i‖
  have e : 0 < R := by unfold R;positivity
  have C := LocalProduct.family h le_rfl e (by unfold R;linarith only [k])
    (by rw [dist_self];unfold R;linarith only [k])
  apply Cascade.image_disk _ C
  rw [(state _ _ _).2.deriv]
  exact le_rfl

public theorem extend (s : c ∉ attracting) (k : 1 ≤ K) (v : 0 < d)
    (t : 1 ≤ T) (p : 0 < ι) (q : ι ≤ 1) (u : 1 ≤ C)
    (h : Leg ((quad c)^[m]) c x {z | Earlier c 1 z} C ι d)
    (a : ‖critical m c‖ ≤ cost T K*‖critical j c‖)
    (b : d*‖dyn c m‖ ≤ 128*K*‖critical j c‖)
    (f : Wide c i j (50000*size T C K)) :
    InjOn ((quad c)^[i+(m+1)]) (ball x (small ι C*d)) := by
  rw [iterate_add]
  exact (f.inj s (one_pos.trans_le (size_one t u k))).comp
    (next s p v (one_pos.trans_le u) h) (landing s k v q u h a b)

end HalfProduct

end
end MandelbrotArea.Periods.Surgery
