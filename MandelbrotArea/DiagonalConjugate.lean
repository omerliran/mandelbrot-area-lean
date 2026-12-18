module

public import MandelbrotArea.RationalTriple
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.ConjConj

/-!
Conjugation of diagonals

Reflection conjugates each Taylor coefficient. The proof uses
divided slopes at zero, so all three extractions are ordinary
holomorphic Taylor coefficients.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Diagonal
noncomputable section

open scoped ComplexConjugate
open Reversion

public lemma conjugate {f : ℂ → ℂ} (a : AnalyticAt ℂ f 0) (n : ℕ) :
    coeff (fun z ↦ conj (f (conj z))) n = conj (coeff f n) := by
  induction n generalizing f with
  | zero => rw [zero,zero,map_zero]
  | succ n ih =>
    have y : AnalyticAt ℂ (fun z ↦ conj (f (conj z))) 0 :=
      (show AnalyticAt ℂ f (conj 0) by rwa [map_zero]).conj_conj
    have k : AnalyticAt ℂ (fun z ↦ conj (dslope f 0 (conj z))) 0 :=
      (show AnalyticAt ℂ (dslope f 0) (conj 0) by rw [map_zero]; exact a.dslope).conj_conj
    have e : dslope (fun z ↦ conj (f (conj z))) 0 =ᶠ[𝓝 0] fun z ↦ conj (dslope f 0 (conj z)) := by
      refine (y.dslope.frequently_eq_iff_eventually_eq k).mp (Eventually.frequently ?_)
      filter_upwards [self_mem_nhdsWithin] with z hz
      have ne : z ≠ 0 := hz
      rw [dslope_of_ne _ ne,dslope_of_ne _ (show conj z ≠ 0 by simpa using ne)]
      simp [slope_def_field]
    rw [← divided y,coeff_congr e,ih a.dslope,divided a]

variable {F : Triple}

public theorem reflected (h : IsRat F) (n : ℕ) :
    diagonal (reflect F) n = conj (diagonal F n) := by
  let P : Plane := fun z s ↦ coeff (F z s) n
  have a : AnalyticAt ℂ (uncurry P) (0,0) := analytic_coeff h.analytic n
  have l : Tendsto (fun p : ℂ × ℂ ↦ (conj p.1,conj p.2)) (𝓝 (0,0)) (𝓝 (0,0)) := by
    simpa using (((Complex.continuous_conj.comp continuous_fst).prodMk
      (Complex.continuous_conj.comp continuous_snd)).tendsto ((0:ℂ),(0:ℂ)))
  have e : uncurry (fun z s ↦ coeff (reflect F z s) n) =ᶠ[𝓝 (0,0)]
      uncurry (fun z s ↦ conj (P (conj z) (conj s))) := by
    filter_upwards [l.eventually (slices h.analytic)] with p hp
    exact conjugate hp n
  have u : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_conj.tendsto 0
  rw [diagonal,diag_congr e,diag]
  refine Eq.trans (coeff_congr (g:=fun z ↦ conj (coeff (P (conj z)) n)) ?_ n)
    (conjugate (analytic_coeff a n) n)
  filter_upwards [u.eventually (slices a)] with z hz
  exact conjugate hz n

public lemma scale3 (h : IsRat F) (c : ℂ) (n : ℕ) :
    diagonal (fun z s w ↦ c*F z s w) n = c*diagonal F n := by
  let P : Plane := fun z s ↦ coeff (F z s) n
  have a : AnalyticAt ℂ (uncurry P) (0,0) := analytic_coeff h.analytic n
  have e : uncurry (fun z s ↦ coeff (fun w ↦ c*F z s w) n) =ᶠ[𝓝 (0,0)]
      uncurry (fun z s ↦ c * P z s) := (slices h.analytic).mono fun _ l ↦ scale l c n
  rw [diagonal,diag_congr e,diag]
  refine Eq.trans (coeff_congr (g:=fun z ↦ c * coeff (P z) n) ?_ n) (scale (analytic_coeff a n) c n)
  exact (slices a).mono fun _ t ↦ scale t c n

end
end MandelbrotArea.Diagonal
