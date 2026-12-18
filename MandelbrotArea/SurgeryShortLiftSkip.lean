module

public import MandelbrotArea.SurgeryShortLiftInterior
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
# A substantial inward change bypasses the rest of a short block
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

@[expose] public def Along (c y z : ℂ) (n i : ℕ) (R : ℝ) :=
  Backward.Inverse c y ((quad c)^[n-i] z) i R

public lemma Along.mono (g : Along c y z n i R) (p : 0 < r) (v : r ≤ R) :
    Along c y z n i r := LocalProduct.restriction g p v

public lemma avoid (G : Pullback c y i R g) (l : v ∈ disk) (e : g v = c)
    (u : ε ≤ 1/8) (a : ε < ‖v‖)
    (h : A ≤ (R-dist (critical i c) y)*‖dyn c i‖)
    (s : ∀ k < m, 4*R^2 < A*‖critical k c‖^2)
    (k : ℕ) (t : k < m) (o : ‖w‖ < ε) : g w ≠ critical k c := by
  intro E
  have b : w ∈ disk := mem_ball_zero_iff.mpr (by linarith only [o,u])
  rcases k with _|k
  · have r := G.inj b l (E.trans e.symm)
    exact o.not_ge (r.symm ▸ a.le)
  have d := distance G l e (o.trans_le u)
  rw [E,Gap.square_distance] at d
  exact (s k (by omega)).not_ge ((mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans d)

public theorem skip (G : Pullback c y i R g) (b : g 0 = (quad c)^[n-i] z)
    (l : v ∈ disk) (e : g v = c) (p : 0 < ε)
    (u : ε ≤ 1/8) (a : ε < ‖v‖)
    (h : A ≤ (R-dist (critical i c) y)*‖dyn c i‖)
    (s : ∀ k < m, 4*R^2 < A*‖critical k c‖^2)
    (j : i ≤ k) (d : k ≤ n) (w : k ≤ i+m) :
    Along c y z n k (R*ε) := by
  have W := Backward.narrow G p (by linarith only [u])
  apply Backward.extend W j
  · rw [← iterate_add_apply,show k-i+(n-k)=n-i by omega]
    simpa only [Backward.restrict,mul_zero] using b.symm
  rintro q t ⟨x,v',E⟩
  exact avoid G l e u a h s q (by omega) (Backward.inner p v') E

end ShortLift

end
end MandelbrotArea.Periods.Surgery
