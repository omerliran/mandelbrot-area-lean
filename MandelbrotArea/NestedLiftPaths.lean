module

public import MandelbrotArea.NestedLiftBasic
import MandelbrotArea.AnnulusTurnSquare
import MandelbrotArea.AnnulusTurnUnique

/-!
# Endpoints of paths lifted through a disk projection

Lift a homotopy with fixed endpoints to the disk. Uniqueness on the
four sides identifies its two path lifts and keeps both ends fixed.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {U : Set ℂ} {P : ℂ → ℂ} {x : ℂ} {γ β : I → ℂ} {H : I × I → ℂ}

public theorem Projection.path (d : Projection U P) (o : IsOpen U)
    (c : Continuous γ) (m : ∀ t, γ t ∈ U) (a : x ∈ disk) (e : P x = γ 0) :
    ∃ Q : I → ℂ, Continuous Q ∧ (∀ t, Q t ∈ disk) ∧ (∀ t, P (Q t) = γ t) ∧ Q 0 = x := by
  obtain ⟨Q,b,v,w,r⟩ := d.square o (H := fun q => γ q.2) (c.comp continuous_snd)
    (fun q => m q.2) a e
  exact ⟨fun t => Q (0,t),b.comp (continuous_const.prodMk continuous_id'),
    fun t => v (0,t),fun t => w (0,t),r⟩

public theorem Projection.same_end (d : Projection U P) (o : IsOpen U)
    (c : Continuous γ) (b : Continuous β) (m : ∀ t, γ t ∈ disk) (n : ∀ t, β t ∈ disk)
    (h : Continuous H) (u : ∀ q, H q ∈ U)
    (start : ∀ t, H (0,t) = P (γ t)) (finish : ∀ t, H (1,t) = P (β t))
    (left : ∀ t, H (t,0) = P (γ 0)) (right : ∀ t, H (t,1) = P (γ 1))
    (e : γ 0 = β 0) : γ 1 = β 1 := by
  obtain ⟨Q,k,v,w,r⟩ := d.square o h u (m 0) (start 0).symm
  have row (s : I) : Continuous (fun t : I => Q (s,t)) :=
    k.comp (continuous_const.prodMk continuous_id')
  have col (t : I) : Continuous (fun s : I => Q (s,t)) :=
    k.comp (continuous_id'.prodMk continuous_const)
  have a := d.path_unique o (row 0) c (fun t => v (0,t)) m
    (fun t => (w _).trans (start t)) r
  have l := d.path_unique o (col 0) (continuous_const (y := γ 0))
    (fun t => v (t,0)) (fun _ => m 0) (fun t => (w _).trans (left t)) r
  have j := d.path_unique o (col 1) (continuous_const (y := γ 1))
    (fun t => v (t,1)) (fun _ => m 1) (fun t => (w _).trans (right t)) (a 1)
  have f := d.path_unique o (row 1) b (fun t => v (1,t)) n
    (fun t => (w _).trans (finish t)) ((l 1).trans e)
  exact (j 1).symm.trans (f 1)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
