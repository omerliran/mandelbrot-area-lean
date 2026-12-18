module

public import MandelbrotArea.RimReturnApproximation
public import MandelbrotArea.RimReturnAccess
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A disk inside a bounded open set connecting two given points
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Shape

variable {U V W H P Q : Set ℂ}

@[expose] public def via (U : Set ℂ) (r : ℝ) :=
  {z | ∃ F : ℂ → ℂ, Sheet F ∧ F 0 = 0 ∧ MapsTo F disk U ∧ z ∈ F '' ball 0 r}

public lemma via_mono (h : r ≤ R) : via U r ⊆ via U R := by
  rintro z ⟨F,s,e,j,b⟩
  exact ⟨F,s,e,j,image_mono (ball_subset_ball h) b⟩

public lemma via_open (p : r < 1) (U : Set ℂ) : IsOpen (via U r) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨F,s,e,j,v,u,rfl⟩
  have m := ball_subset_ball p.le u
  have b := (s.ana _ m).hasStrictDerivAt.map_nhds_eq
    (s.inj.deriv_ne_zero isOpen_ball m (s.ana _ m))
  rw [← b]
  exact mem_of_superset (image_mem_map (isOpen_ball.mem_nhds u))
    (fun z t ↦ ⟨F,s,e,j,t⟩)

public theorem corridor (a : z ∈ reachable U) (p : 0 < R) (q : U ⊆ ball 0 R) :
    ∃ r ∈ Ioo (0:ℝ) 1, z ∈ via U r := by
  obtain ⟨P,h,b,d,k,l⟩ := route a
  obtain ⟨_,r₀,j,w⟩ := access h.isOpen b k l
  obtain ⟨r,t,u⟩ := exists_between (max_lt zero_lt_one j)
  have y := (max_lt_iff.mp t).1
  obtain ⟨F,G,A,B,H,X,Y⟩ := approximation h y u k p (d.trans q)
  have e : ‖G z‖ < r :=
    (w H.ana H.into H.zero).trans_lt (max_lt_iff.mp t).2
  let v := G z / (r:ℂ)
  have v₀ : ‖v‖ < 1 := by
    unfold v
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg y.le,div_lt_one y]
    exact e
  obtain ⟨s,m,n⟩ := exists_between v₀
  have Z := (initial (0:ℂ) y).1.source
  have L := maps y
  have T : Sheet (F ∘ linear r) :=
    ⟨fun _ a ↦ (A _ (ball_subset_ball u.le (L a))).comp (Z.ana _ a),
      Y.comp Z.inj L⟩
  refine ⟨s,⟨(norm_nonneg _).trans_lt m,n⟩,_,T,by simp [linear,B],
    (X.comp L).mono_right d,v,mem_ball_zero_iff.mpr m,?_⟩
  rw [comp_apply,linear,show (r:ℂ)*v = G z from
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr y.ne'),H.back _ l]

public theorem compact_via (a : IsCompact V) (b : IsPreconnected V)
    (d : 0 ∈ V) (h : IsOpen U) (j : V ⊆ U) (p : 0 < R) (q : U ⊆ ball 0 R) :
    ∃ r ∈ Ioo (0:ℝ) 1, V ⊆ via U r := by
  let T := Ioo (0:ℝ) 1
  have : Nonempty T := ⟨⟨1/2,by constructor <;> norm_num⟩⟩
  have G : V ⊆ ⋃ t : T, via U t := by
    intro z l
    obtain ⟨r,m,v⟩ := corridor (reach h b j d l) p q
    exact mem_iUnion.mpr ⟨⟨r,m⟩,v⟩
  have W : Directed (· ⊆ ·) (fun t : T ↦ via U t) := by
    intro x y
    rcases le_total (x:ℝ) y with L|L
    · exact ⟨y,via_mono L,subset_rfl⟩
    exact ⟨x,subset_rfl,via_mono L⟩
  obtain ⟨r,N⟩ := a.elim_directed_cover _ (fun t ↦ via_open t.property.2 U) G W
  exact ⟨_,r.property,N⟩

end Shape

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
