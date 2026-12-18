module

public import MandelbrotArea.SurgerySingleDeepCrossing
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# A uniform lower bound despite a single deep return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace SingleDeep

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Ramified.Landing.FullPull


namespace Simple
variable (a₀ : Simple c j m r)
include a₀

public theorem exit (l : j < m) (t : 0 < d) (h : d ≤ r^2)
    (v : 0 < M) (y : ∀ k ≤ j, M ≤ ‖dyn c k‖)
    (b : dist (critical (j+1) c) c ≤ d/4)
    (u : ∀ i < m, d ≤ ‖(quad c)^[i] z‖^2) :
    Free c z m (d/8192*M/1024) := by
  have o (i) (a : 0 < i) (f : i ≤ m) : d ≤ dist ((quad c)^[i] z) c := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
    rw [iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    exact u i f
  intro i q g G e w
  rcases le_or_gt i j with x|x
  · have D : Cascade.Wide c j (d/8192*M/1024) := by
      apply Cascade.wide (by positivity) v (d:=d) _ y
      · exact fun _ f ↦ h.trans (a₀.prior_sq f)
      linarith only [mul_pos t v]
    obtain ⟨f,F,p⟩ := Cascade.family (by positivity) D i x
    obtain ⟨a,k,j⟩ := w
    have r := Cascade.midpoint G F k (j.trans p.symm)
    rw [e,p] at r
    have Q : d*M ≤ dist ((quad c)^[m-i] z) c * ‖dyn c i‖ :=
      mul_le_mul (o _ (by omega) (Nat.sub_le _ _)) (y i x) v.le dist_nonneg
    change dist ((quad c)^[m-i] z) c * ‖dyn c i‖ ≤ _ at r
    linarith only [r,Q,mul_pos t v]
  have R := a₀.crossing x q t h v y G w
  rw [e,← iterate_add_apply] at R
  have J := o (j+1+(m-i)) (by omega) (by omega)
  linarith only [J,R,b,t,dist_triangle ((quad c)^[j+1+(m-i)] z) (critical (j+1) c) c]

end Simple

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
