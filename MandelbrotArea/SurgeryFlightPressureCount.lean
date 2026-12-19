module

public import MandelbrotArea.SurgeryFlightPressureEven
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# A finite-degree regular form permits only finitely many inverse marks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}

public lemma nonvanishing (b : b₀ ≠ 0) (o : IsOpen V₀) (u : V₀.Nonempty)
    (g : InjOn G V₀) :
    ∃ y ∈ V₀, ∃ z : ℂ, z^2 = G y ∧ poly b₀ z ≠ 0 := by
  obtain ⟨y,m⟩ := u
  have I := (infinite_of_mem_nhds _ (o.mem_nhds m)).image g
  by_contra! h
  apply I
  refine ((((full b₀).roots.toFinset.finite_toSet).image (fun z : ℂ ↦ z^2)).subset ?_)
  rintro _ ⟨w,f,rfl⟩
  obtain ⟨z,r⟩ := IsAlgClosed.exists_pow_nat_eq (G w) (by decide : 0 < (2:ℕ))
  refine ⟨z,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (full_ne b)).mpr ?_),r⟩
  exact (full_eval _ _).trans (h w f z r)

/-- An inverse branch on a connected domain, containing both the origin
and a point mapped to zero, with equality of transport on one subdomain. -/
public structure Trace (G H : ℂ → ℂ) (D V : Set ℂ) : Prop where
  domain : IsOpen D
  connected : IsPreconnected D
  zero : 0 ∈ D
  marked : ∃ x ∈ D, G x = 0
  analytic : AnalyticOnNhd ℂ G D
  injective : InjOn G D
  test : IsOpen V
  nonempty : V.Nonempty
  sub : V ⊆ D
  direct : ∃ v : ℂ, Direct G H v V

public theorem Trace.member (h : Trace G (poly b₀) D V₀) (b : b₀ ≠ 0) :
    G 0 ∈ (double b₀).roots := by
  obtain ⟨x,t,v⟩ := h.marked
  obtain ⟨_,e,y,f⟩ := root h.connected h.zero t v h.test h.sub h.analytic
    (fun z m ↦ h.injective.deriv_ne_zero h.domain m (h.analytic _ m))
    (full_analytic b₀) (even_analytic b₀) (even_eval b₀)
    (nonvanishing b h.test h.nonempty (h.injective.mono h.sub)) h.direct.choose_spec
  exact Polynomial.mem_roots'.mpr ⟨fun w ↦ f (by rw [w,Polynomial.eval_zero]),e⟩

public theorem count {ι : Type} [Fintype ι] {F : ι → ℂ → ℂ}
    (b : b₀ ≠ 0) (h : ∀ i, ∃ D V, Trace (F i) (poly b₀) D V)
    (v : Injective (fun i ↦ F i 0)) :
    Fintype.card ι ≤ N/2 := by
  have U : (Finset.univ.image (fun i ↦ F i 0)).val ⊆ (double b₀).roots := by
    intro z m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨_,_,t⟩ := h i
    exact t.member b
  have J := (Polynomial.card_le_degree_of_subset_roots U).trans (degree b₀)
  rwa [Finset.card_image_of_injective _ v,Finset.card_univ] at J

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
