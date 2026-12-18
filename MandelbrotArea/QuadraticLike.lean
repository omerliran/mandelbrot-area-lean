module

public import MandelbrotArea.ConnectedPullback
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quadratic-like restrictions and primitive infinite renormalization

These definitions refer only to iterates of the original map. The
source and target are open topological disks and the map is proper.
In conformal disk coordinates it is exactly squaring. Connectedness
and disjointness are required of the actual nonescaping sets.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

@[expose] public def disk := ball (0:ℂ) 1

/-- Holomorphic disk coordinates with holomorphic-inverse data expressed
as injectivity and openness. -/
public structure DiskMap (φ : ℂ → ℂ) (U : Set ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ φ disk
  bij : BijOn φ disk U
  openImage : ∀ A, IsOpen A → A ⊆ disk → IsOpen (φ '' A)

public lemma DiskMap.homeo {φ : ℂ → ℂ} {U : Set ℂ} (d : DiskMap φ U) :
    Nonempty (↥disk ≃ₜ ↥U) := by
  let e := d.bij.equiv φ
  have co : Continuous (fun z : ↥disk ↦ φ z) := d.analytic.continuousOn.domRestrict
  have op : IsOpenMap (fun z : ↥disk ↦ φ z) := by
    intro s hs
    rw [show (fun z : ↥disk ↦ φ z) '' s = φ '' (Subtype.val '' s) from (image_comp _ _ _)]
    exact d.openImage _ (isOpen_ball.isOpenMap_subtype_val s hs) (image_subset_iff.mpr
      fun z _ ↦ z.property)
  exact ⟨e.toHomeomorphOfContinuousOpen (co.subtype_mk (fun z ↦ d.bij.mapsTo z.property))
    (op.codRestrict (fun z ↦ d.bij.mapsTo z.property))⟩

public lemma DiskMap.of_entire {φ : ℂ → ℂ} {U : Set ℂ}
    (a : ∀ z, AnalyticAt ℂ φ z) (b : BijOn φ disk U) : DiskMap φ U := by
  have an : AnalyticOnNhd ℂ φ univ := fun z _ ↦ a z
  obtain ⟨x,hx⟩|op := an.is_constant_or_isOpenMap
  · have e := b.injOn (show (0:ℂ) ∈ disk by simp [disk])
      (show (1/2:ℂ) ∈ disk by norm_num [disk]) ((hx 0).trans (hx _).symm)
    norm_num at e
  · exact ⟨fun z _ ↦ a z,b,fun A h _ ↦ op A h⟩

public structure QuadraticLike (f : ℂ → ℂ) (U V : Set ℂ) : Prop where
  open_source : IsOpen U
  open_target : IsOpen V
  relatively_compact : IsCompact (closure U)
  inside : closure U ⊆ V
  analytic : AnalyticOnNhd ℂ f U
  maps : MapsTo f U V
  proper : ∀ K ⊆ V, IsCompact K → IsCompact (U ∩ f ⁻¹' K)
  degree_two : ∃ φ ψ : ℂ → ℂ, DiskMap φ U ∧ DiskMap ψ V ∧ φ 0 = 0 ∧
    ∀ z ∈ disk, f (φ z) = ψ (z^2)

@[expose] public def filled (f : ℂ → ℂ) (U : Set ℂ) :=
  {x : ℂ | ∀ n : ℕ, f^[n] x ∈ U}

/-- Primitive Douady-Hubbard renormalization at a specified period.
No restriction is imposed on the shape of the two disks. -/
public structure Primitive (c : ℂ) (q : ℕ) (U V : Set ℂ) : Prop where
  period : 1 < q
  restriction : QuadraticLike ((quad c)^[q]) U V
  critical : 0 ∈ filled ((quad c)^[q]) U
  compact : IsCompact (filled ((quad c)^[q]) U)
  connected : IsConnected (filled ((quad c)^[q]) U)
  separate : ∀ i j : ℕ, i < j → j < q →
    Disjoint ((quad c)^[i] '' filled ((quad c)^[q]) U)
      ((quad c)^[j] '' filled ((quad c)^[q]) U)

/-- The definition requires an infinite sequence of nested primitive
restrictions, independently of any choice of parameter windows. -/
@[expose] public def PrimitiveInfinite (c : ℂ) :=
  ∃ (q : ℕ → ℕ) (U V : ℕ → Set ℂ), StrictMono q ∧
    (∀ j, q j ∣ q (j+1)) ∧ (∀ j, Primitive c (q j) (U j) (V j)) ∧
    (∀ j, filled ((quad c)^[q (j+1)]) (U (j+1)) ⊆ filled ((quad c)^[q j]) (U j))

namespace QuadraticLike

variable {f : ℂ → ℂ} {U V : Set ℂ} (h : QuadraticLike f U V)
include h

public theorem disks : Nonempty (↥disk ≃ₜ ↥U) ∧ Nonempty (↥disk ≃ₜ ↥V) := by
  obtain ⟨_,_,a,b,_⟩ := h.degree_two
  exact ⟨a.homeo,b.homeo⟩

public theorem critical_fiber {x : ℂ} (hx : x ∈ U) (e : f x = f 0) : x = 0 := by
  obtain ⟨φ,ψ,a,b,k,comp⟩ := h.degree_two
  obtain ⟨z,hz,rfl⟩ := a.bij.surjOn hx
  have hz' : z^2 ∈ disk := by
    rw [disk,mem_ball_zero_iff,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz) (by decide)
  have o : (0:ℂ) ∈ disk := by simp [disk]
  have p : f 0 = ψ 0 := by simpa [k] using comp 0 o
  rw [comp z hz,p] at e
  rw [eq_zero_of_pow_eq_zero (b.bij.injOn hz' o e),k]

public lemma critical_mem : 0 ∈ U := by
  obtain ⟨φ,_,a,_,k,_⟩ := h.degree_two
  exact k ▸ (show φ 0 ∈ U from a.bij.mapsTo (by simp [disk]))

end QuadraticLike

end
end MandelbrotArea.Periods.Renorm
