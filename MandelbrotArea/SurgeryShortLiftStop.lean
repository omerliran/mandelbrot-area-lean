module

public import MandelbrotArea.SurgeryShortLiftJoin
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
# Short critical avoidance bounds the derivative at a central encounter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShortLift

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
open OptimalProduct

public lemma early (s : c ∉ attracting) (X : Rule c y n m A L) (h : i < n)
    (g : dist (critical i c) y < L) (w : 64*r^2*‖dyn c i‖ < L) :
    ∀ k < m, r ≤ ‖critical k c‖ := by
  intro k l
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (no_short_of_out s i).nonzero)
  linarith only [X.clear k l,w,show 0 ≤ r^2*‖dyn c i‖ by positivity,
    mul_le_mul_of_nonneg_right (X.floor i h g) (sq_nonneg ‖critical k c‖)]

public theorem Control.stop (F : Control q K C)
    (s : c ∉ attracting) (p : 0 < d) (t : dist x z ≤ K*d)
    (w : ∀ i < n, ∀ y, (quad c)^[i] y = 0 → d ≤ dist z y)
    (X : Rule c y n m A L) (v : 0 < ε) (h : ε ≤ 1/8) (u : 256*ε*C^2 < 1)
    (e : Stop c y z n ε L)
    (r : ∀ i < n, dist (critical i c) y < L → n ≤ q*m+(i+1)) :
    dist ((quad c)^[n] x) y ≤ 2*L ∧ d*‖deriv ((quad c)^[n]) x‖ ≤ L := by
  obtain ⟨i,j,R,g,b,d',a,o,z'⟩ := e.data
  have e' : dist (critical i c) y < L := by
    linarith only [a,b,d',mul_le_mul_of_nonneg_right h b.le]
  have l : i < n := by omega
  have k := r i l e'
  obtain ⟨t',f,y',j'⟩ := width v b (norm_pos_iff.mpr (no_short_of_out s i).nonzero) u z'
  have a' := early s X l e' (j'.trans_le d')
  obtain ⟨p',t''⟩ := F (n:=j) s f p t (fun i a ↦ w i (by omega)) (by omega) a' y'
  obtain ⟨m',u'⟩ := join o j' p p' t'' g
  exact ⟨by linarith only [dist_triangle ((quad c)^[n] x) (critical i c) y,m',d',e'],
    u'.trans d'⟩

end ShortLift

end
end MandelbrotArea.Periods.Surgery
