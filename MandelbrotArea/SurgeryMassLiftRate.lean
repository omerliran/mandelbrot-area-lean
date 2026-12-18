module

public import MandelbrotArea.SurgeryMassLiftGuard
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
# Derivative transfer under the weighted test
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace MassLift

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
open ShortLift

public theorem rate (k : 1 ≤ K) (a : 0 < ι) (q : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c x y z : ℂ} {n m : ℕ} {M d T : ℝ},
      c ∉ attracting → 0 < d → 0 < M → 0 < m → n ≤ q*m →
      dist x z ≤ K*d → (∀ i < n, ∀ y, (quad c)^[i] y = 0 → d ≤ dist z y) →
      M ≤ ‖deriv ((quad c)^[n]) x‖ →
      MassLift.Bound c y n m (ι*d*M) T → dist ((quad c)^[n] z) y + d*M ≤ T →
      M ≤ B*‖deriv ((quad c)^[n]) z‖ := by
  obtain ⟨C,b,F⟩ := ShortLift.control k q
  obtain ⟨ε,p,u,g⟩ := ShortLift.fraction b
  let σ := min (ι/32) (1/2)
  have l : 0 < σ := by unfold σ; positivity
  have l' : σ ≤ 1/2 := min_le_right _ _
  let β := σ*(ε/2)^q
  have t : 0 < β := by unfold β; positivity
  let B := max 2 (32*K/β)
  have b₀ : 2 ≤ B := le_max_left _ _
  have b₁ : 32*K ≤ B*β := (div_le_iff₀ t).mp (le_max_right _ _)
  refine ⟨B,by linarith only [b₀],?_⟩
  intro c x y z n m M d T s D P v w e f h Y Z
  have Q := mul_pos D P
  let L := σ*(d*M)
  have j : 0 < L := mul_pos l Q
  have j' : L < d*M := mul_lt_of_lt_one_left Q (by linarith only [l'])
  have J : 32*L ≤ ι*d*M := by
    unfold L
    linarith only [mul_le_mul_of_nonneg_right (show σ ≤ ι/32 from min_le_left _ _) Q.le]
  obtain ⟨A,V⟩ := Y.rule s v j J
    ((add_le_add le_rfl j'.le).trans Z)
  rcases V.lift p u s j w rfl with q'|q'
  · have W := (Paid.stop F s D e f V p u g q' (fun _ _ _ ↦ by omega)).2
    exact False.elim (j'.not_ge ((mul_le_mul_of_nonneg_left h D.le).trans W))
  by_contra! r
  have U : 32*dist x z*‖deriv ((quad c)^[n]) z‖ < L*(ε/2)^q := by
    unfold L
    unfold β at t b₁
    linarith only [mul_lt_mul_of_pos_left r (mul_pos D t),
      mul_le_mul_of_nonneg_right b₁ (mul_nonneg D.le (norm_nonneg (deriv ((quad c)^[n]) z))),
      mul_le_mul_of_nonneg_right e (norm_nonneg (deriv ((quad c)^[n]) z))]
  exact r.not_ge (h.trans ((InnerBridge.move q' U).2.trans
    (mul_le_mul_of_nonneg_right b₀ (norm_nonneg _))))


public theorem tube (k : 1 ≤ K) (p : 0 < η) (u : η ≤ 1) (a : 0 < ι) (q : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {c x z y : ℂ} {n m : ℕ} {d M T : ℝ},
      c ∉ attracting → 0 < d → 0 < m → n ≤ q*m →
      MassLift.Bound c ((quad c)^[n] x) n m (ι*d*M) T →
      dist ((quad c)^[n] y) ((quad c)^[n] x) + d*M ≤ T →
      0 < M → M ≤ ‖deriv ((quad c)^[n]) x‖ →
      z ∈ Tube x {r | Earlier c n r} K η d → y ∈ closedBall z (η/2*d) →
      M ≤ L * ‖deriv ((quad c)^[n]) y‖ := by
  have t := half_pos p
  let C := (K+1)/(η/2)
  have v : 1 ≤ C := (one_le_div t).mpr (by linarith only [u,k])
  obtain ⟨L,l,Q⟩ := MassLift.rate v a q
  refine ⟨L,one_pos.trans_le l,?_⟩
  intro c x z y n m d M T s H V A Y E P B w e
  have j := expand_tube H u w e
  have h : η/2*d ≤ d := mul_le_of_le_one_left H.le (by linarith only [u])
  refine Q s (mul_pos t H) P V A ?_ (fun i a r f ↦ j.2 r ⟨i,a,f⟩) B
    (Y.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h a.le) P.le)) ?_
  · rw [dist_comm,← mul_assoc,show C*(η/2)=K+1 by exact div_mul_cancel₀ _ t.ne']
    exact j.1
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h P.le)) E

end MassLift

end
end MandelbrotArea.Periods.Surgery
