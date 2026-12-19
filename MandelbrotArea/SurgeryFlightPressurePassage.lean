module

public import MandelbrotArea.SurgeryFlightPressureSupply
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
# Simultaneous compactness of inverse charts and their marked points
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
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}

public structure Passage (c : ℂ) (κ₀ ν₀ : ι → ℕ) (P₀ V₁ : ι → ℂ)
    (Y : ι → ℂ → ℂ) (G : ℂ → ℂ) (p v : ℂ) (l : Filter ι) (K : ℝ) : Prop where
  marker : ∀ i, Marker c (κ₀ i) (ν₀ i) (Y i) (P₀ i) (V₁ i) K
  base : Tendsto P₀ l (𝓝 p)
  factor : Tendsto V₁ l (𝓝 v)
  family : Family G K
  chart : ∀ z, ‖z‖ < 1 → Regular l Y G z
  slope : ∀ z, ‖z‖ < 1 → Regular l (deriv ∘ Y) (deriv G) z
  inside : ‖p‖ < 1
  zero : G p = 0
  scale : 1 ≤ ‖v‖

public theorem passage (L : Ultrafilter ι)
    (h : ∀ i, Marker c (κ₀ i) (ν₀ i) (Y i) (P₀ i) (V₁ i) K) :
    ∃ G p v, Passage c κ₀ ν₀ P₀ V₁ Y G p v (L:Filter ι) K := by
  obtain ⟨p,P⟩ := Univalent.cluster L P₀ (fun i ↦ (h i).inside.le)
  obtain ⟨v,V⟩ := Univalent.cluster L V₁ (fun i ↦ (h i).size)
  obtain ⟨G,F,H⟩ := Family.compact L (fun i ↦ (h i).family)
  have w : 1 ≤ K*(1-‖p‖) :=
    ge_of_tendsto ((tendsto_const_nhds.sub P.norm).const_mul K)
      (Eventually.of_forall fun i ↦ (h i).guard)
  have r := sub_pos.mp (pos_of_mul_pos_right (one_pos.trans_le w) F.pos.le)
  refine ⟨G,p,v,h,P,V,F,fun _ j ↦ (H _ j).1,fun _ j ↦ (H _ j).2,r,?_,
    ge_of_tendsto V.norm (Eventually.of_forall fun i ↦ (h i).scale)⟩
  have j := (H _ r).1.comp tendsto_id P
  exact tendsto_nhds_unique j (tendsto_const_nhds.congr'
    (Eventually.of_forall fun i ↦ (h i).zero.symm))

public theorem joint (L : Ultrafilter ι)
    (s : InfiniteReturns c) (h : ¬Ample c) (b : 1 ≤ B) (N : ℕ) :
    ∃ K r : ℝ, 1 ≤ K ∧ 0 < r ∧ ∀ {κ₀ : ι → ℕ},
    (∀ i, ‖critical (κ₀ i) c‖ < r) → (∀ i, Shielded c (κ₀ i) B) →
    ∃ G : Fin N → ℂ → ℂ,
      Injective (fun i ↦ G i 0) ∧
      ∀ i, ∃ ν₀ P₀ V₁ Y p v, Passage c κ₀ ν₀ P₀ V₁ Y (G i) p v (L:Filter ι) K := by
  obtain ⟨K,r,g,d,H⟩ := supply s h b N
  refine ⟨K,r,g,d,?_⟩
  intro κ₀ t W
  choose n Y P V F using fun i ↦ H (t i) (W i)
  choose G p v D using fun j ↦ passage L (fun i ↦ (F i).1 j)
  refine ⟨G,?_,fun j ↦ ⟨_,_,_,_,_,_,D j⟩⟩
  intro i j e
  by_contra ne
  have T (i : Fin N) : Tendsto (fun a ↦ Y a i 0) (L:Filter ι) (𝓝 (G i 0)) :=
    ((D i).chart 0 (by simp)).comp tendsto_id tendsto_const_nhds
  have U : 1 ≤ 4*K*dist (G i 0) (G j 0) :=
    ge_of_tendsto (((T i).dist (T j)).const_mul (4*K))
      (Eventually.of_forall fun a ↦ (F a).2 i j ne)
  change G i 0 = G j 0 at e
  rw [e,dist_self,mul_zero] at U
  exact zero_lt_one.not_ge U

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
