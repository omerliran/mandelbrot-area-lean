module

public import MandelbrotArea.SurgeryShortLiftRate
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
# Derivative transfer along a corridor using the short test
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

public theorem tube (k : 1 ≤ K) (p : 0 < η) (u : η ≤ 1) (a : 0 < ι) (q : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {c x z y : ℂ} {n m : ℕ} {d M T : ℝ},
      c ∉ attracting → 0 < d → 0 < m → n ≤ q*m →
      Guard c ((quad c)^[n] x) n m (ι*d*M) T →
      dist ((quad c)^[n] y) ((quad c)^[n] x) + d*M ≤ T →
      0 < M → M ≤ ‖deriv ((quad c)^[n]) x‖ →
      z ∈ Tube x {r | Earlier c n r} K η d → y ∈ closedBall z (η/2*d) →
      M ≤ L * ‖deriv ((quad c)^[n]) y‖ := by
  have t := half_pos p
  let C := (K+1)/(η/2)
  have v : 1 ≤ C := (one_le_div t).mpr (by linarith only [u,k])
  obtain ⟨L,l,Q⟩ := rate v a q
  refine ⟨L,one_pos.trans_le l,?_⟩
  intro c x z y n m d M T s H V A Y E P B w e
  have j := expand_tube H u w e
  have h : η/2*d ≤ d := mul_le_of_le_one_left H.le (by linarith only [u])
  refine Q s (mul_pos t H) P V A ?_ (fun i a r f ↦ j.2 r ⟨i,a,f⟩) B
    (Y.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h a.le) P.le)) ?_
  · rw [dist_comm,← mul_assoc,show C*(η/2)=K+1 by exact div_mul_cancel₀ _ t.ne']
    exact j.1
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h P.le)) E

end ShortLift

end
end MandelbrotArea.Periods.Surgery
