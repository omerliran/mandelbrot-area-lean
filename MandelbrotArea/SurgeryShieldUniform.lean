module

public import MandelbrotArea.SurgeryShieldSlope
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Uniform normalized slope on a center-free parameter disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shield

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture


@[expose] public def price (C L : ℝ) := 1056*(3*L^2)*(Real.log (3*C^2)+12)

public theorem uniform (p : 0 < R) (s : Schottky.clear c R n) (u : 0 < i)
    (l : i+m+q ≤ n) (d : Witness c y w i m q C L) (k : 1 ≤ C) (b : 1 ≤ L)
    (a : j ≤ q) (v : Schottky.Pull c R j f) (e : f c = y)
    (t : x ∈ ball c (safe R)) :
    ‖response i m f x‖ ≤ price C L := by
  obtain ⟨r,m₀,o⟩ := d.right
  obtain ⟨g,h,E⟩ := Punctures.extend s (mem_ball_self p) (by omega : r ≤ n) o
  have y₀ := one_pos.trans_le k
  have w₀ := one_pos.trans_le b
  have T := safe_sub p t
  have Z : g c ≠ f c := by rw [E,e]; exact d.distinct
  have D := h.distinct v s (by omega) (by omega) p Z
  have A : ∀ z ∈ ball c R, mark (i+m) z ≠ f z :=
    fun _ v₀ ↦ separated s v₀ (by omega) (by omega : i+m+j ≤ n) (v.ends _ v₀)
  have B : ∀ z ∈ ball c R, mark (i+m) z ≠ g z :=
    fun _ v₀ ↦ separated s v₀ (by omega) (by omega : i+m+r ≤ n) (h.ends _ v₀)
  apply spatial (q:=q) (by positivity : 0 < 3*L^2) (by positivity : 0 < 3*C^2)
    (separated s T u (by omega) (v.ends _ T)) (A _ T) (D _ T)
    (v.ends _ T) (h.ends _ T) a m₀
  · intro z r₀ i₀ j₀
    obtain ⟨φ,V,F⟩ := Punctures.extend s T (by omega : r₀ ≤ n) j₀
    rw [← F]
    apply shift_source p b s u (by omega) (by omega) v V _ t
    rw [e]
    exact d.source _ _ (V.ends _ (mem_ball_self p))
  · apply transport p k (analytic _) h.ana v.ana A D B _ t
    rw [e,E]
    exact d.upper
  apply transport p k h.ana (analytic _) v.ana D A (fun _ l ↦ (B _ l).symm) _ t
  rw [e,E]
  exact d.lower

public theorem extension (p : 0 < R) (s : Schottky.clear c R n) (u : 0 < i)
    (l : i+m+q ≤ n) (d : Witness c y w i m q C L) (k : 1 ≤ C) (b : 1 ≤ L) :
    ∃ j ≤ q, ∃ f, Schottky.Pull c R j f ∧
      AnalyticOnNhd ℂ (response i m f) (ball c R) ∧
      (∀ x ∈ ball c R, response i m f x ≠ 0) ∧
      ∀ x ∈ ball c (safe R), ‖response i m f x‖ ≤ price C L := by
  obtain ⟨j,a,v⟩ := d.left
  obtain ⟨f,r,e⟩ := Punctures.extend s (mem_ball_self p) (by omega : j ≤ n) v
  obtain ⟨A,B⟩ := response_regular s u (m:=m) (by omega) r
  exact ⟨j,a,f,r,A,B,fun _ t ↦ uniform p s u l d k b a r e t⟩

end Shield

end
end MandelbrotArea.Periods.Surgery
