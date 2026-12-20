module

public import MandelbrotArea.SurgeryRootFloorMiddleExcludes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Uniform inverse disks on the middle annulus
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

/-- Relative clearance around the target, on an annulus whose
outer radius is smaller than the initial exclusion radius. -/
@[expose] public def OnRing (c : ℂ) (n : ℕ) (r ε : ℝ) :=
  r+ε*r ≤ ‖critical n c‖ ∧ ‖critical n c‖+ε*r ≤ 3*r

public lemma OnRing.weaken (q : OnRing c n r ε)
    (v : dist (critical i c) (critical n c) ≤ ε/2*r) : OnRing c i r (ε/2) := by
  rw [dist_eq_norm] at v
  refine ⟨?_,?_⟩
  · rw [norm_sub_rev] at v
    linarith only [q.1,v,norm_le_norm_sub_add (critical n c) (critical i c)]
  linarith only [q.2,v,norm_le_norm_sub_add (critical i c) (critical n c)]

/-- A uniform inverse disk for each fixed number of blocks. The
interior lower bound is vacuous when there are just two blocks. -/
public theorem ring_inverse (b : ℕ) (u : 0 < μ) (v : μ ≤ 1) (e : 0 < ε) (w : ε ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {c : ℂ} {n t : ℕ} {r : ℝ}, c ∉ attracting →
      0 < r → n+1 ≤ b*t → OnRing c n r ε → (∀ i < t, 4*r ≤ ‖critical i c‖) →
      (∀ i : ℕ, t ≤ i → i+t < n → μ*r ≤ ‖critical i c‖) →
      Backward.Inverse c (critical n c) c n (δ*r) := by
  induction b generalizing ε with
  | zero =>
    exact ⟨1,one_pos,le_rfl,fun _ _ a ↦ by simp at a⟩
  | succ b ih =>
    obtain ⟨τ,U,V,Y⟩ := ih (half_pos e) (by linarith only [w])
    obtain ⟨η,E,G,H⟩ := contact_scale u
    obtain ⟨C,M,Z⟩ := terminal_select
    have c₀ : 0 < C := by linarith only [M]
    let σ := min (ε/2) (η*τ)
    have P : 0 < σ := by unfold σ; positivity
    have L : σ ≤ ε/2 := min_le_left ..
    have J : σ ≤ 1 := by linarith only [L,w]
    have K : σ/(4*C) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [J,M]
    refine ⟨σ/(4*C),by positivity,by linarith only [K],?_⟩
    intro c n t r s p I A F B
    have rr := mul_pos e p
    have S := mul_le_mul_of_nonneg_right L p.le
    obtain ⟨l,o,j,d,D,W,T,Q⟩ := Z s p (mul_pos P p)
      (mul_le_of_le_one_left p.le J) (by linarith only [S,A.1,rr])
      (by linarith only [S,A.2,rr]) F
    refine terminal_link (d:=d) s p (by linarith only [A.2,rr]) F o j ?_ (by positivity) K ?_
    swap
    · apply le_of_mul_le_mul_left _ c₀
      apply le_of_eq
      calc
        _ = σ*r*‖dyn c l‖ := by field_simp
        _ = _ := by rw [← W, mul_assoc C d]
    by_contra no
    obtain ⟨k,q,g,z,h⟩ := inverse_obstruction D no
    have m : t < n-k := lt_of_not_ge fun b ↦ h.interior.not_ge (Q k q b)
    have V₀ := h.interior
    have a := A.weaken (i:=k) (by
      linarith only [S,V₀,T,dist_triangle (critical k c) (critical l c) (critical n c)])
    rw [Nat.succ_mul] at I
    have Y₀ := Y s p (show k+1 ≤ b*t by omega) a F
      (fun i x y ↦ B i x (by omega))
    have v₀ : 0 < ε/2*r := by positivity
    refine middle_excludes s p F u v B o (by linarith only [a.2,v₀])
      (by linarith only [a.1,v₀,mul_le_of_le_one_left p.le V]) Y₀ E G H ?_ h
    have y : σ ≤ η*τ := min_le_right ..
    linarith only [T,mul_le_mul_of_nonneg_right y p.le,
      dist_nonneg (x:=critical l c) (y:=critical n c)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
