module

public import MandelbrotArea.SurgeryMobius
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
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
# Conformal radii and distances in a centered family of disk coordinates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Induced

open scoped ComplexConjugate
open Visits

variable {T W D : Set ℂ} {q p : ℕ} {F G : ℂ → ℂ}


public structure Coordinates (T : Set ℂ) where
  chart : ℂ → ℂ → ℂ
  bij : ∀ x ∈ T, DiskMap (chart x) T
  center : ∀ x ∈ T, chart x 0 = x

public lemma center_chart (a : DiskMap φ T) (x : ℂ) :
    ∃ f, x ∈ T → DiskMap f T ∧ f 0 = x := by
  let u := invFunOn φ Renorm.disk x
  refine ⟨φ ∘ mobius u,fun h ↦ ?_⟩
  have b : u ∈ Renorm.disk := (invFunOn_pos (a.bij.surjOn h)).1
  have d := mem_ball_zero_iff.mp b
  obtain ⟨y,i⟩ := Recurrence.turn a.analytic a.bij.injOn b
  refine ⟨DiskMap.of_bij y ⟨a.bij.mapsTo.comp (mapsTo_mobius d),i,?_⟩,?_⟩
  · intro z m
    obtain ⟨w,t,rfl⟩ := a.bij.surjOn m
    exact ⟨_,mapsTo_mobius d t,by rw [comp_apply,mobius_mobius d (mem_ball_zero_iff.mp t)]⟩
  rw [comp_apply,mobius_zero]
  exact (invFunOn_pos (a.bij.surjOn h)).2

public lemma coordinates (a : DiskMap φ T) : Nonempty (Coordinates T) := by
  choose f d using center_chart a
  exact ⟨f,fun x m ↦ (d x m).1,fun x m ↦ (d x m).2⟩

namespace Coordinates
variable (P : Coordinates T)

@[expose] public def loc (x : ℂ) := invFunOn (P.chart x) Renorm.disk
@[expose] public def sep (x y : ℂ) := ‖P.loc y x‖
@[expose] public def rad (x : ℂ) := ‖deriv (P.chart x) 0‖

public lemma loc_analytic (p : x ∈ T) : AnalyticOnNhd ℂ (P.loc x) T := (P.bij x p).inverse

public lemma apply_loc (p : x ∈ T) (q : y ∈ T) :
    P.chart x (P.loc x y) = y := (invFunOn_pos ((P.bij x p).bij.surjOn q)).2

public lemma loc_mem (p : x ∈ T) (q : y ∈ T) :
    P.loc x y ∈ Renorm.disk := (invFunOn_pos ((P.bij x p).bij.surjOn q)).1

public lemma loc_apply (p : x ∈ T) (v : z ∈ Renorm.disk) :
    P.loc x (P.chart x z) = z := (P.bij x p).bij.invOn_invFunOn.1 v

public lemma loc_self (p : x ∈ T) : P.loc x x = 0 := by
  simpa only [P.center _ p] using P.loc_apply p Charts.center_mem

public lemma positive (p : x ∈ T) : 0 < P.rad x := norm_pos_iff.mpr
  ((P.bij x p).bij.injOn.deriv_ne_zero isOpen_ball Charts.center_mem
    ((P.bij x p).analytic _ Charts.center_mem))

public lemma bound (p : x ∈ T) (q : y ∈ T) :
    P.sep x y < 1 := mem_ball_zero_iff.mp (P.loc_mem q p)

public lemma distinct (p : x ∈ T) (q : y ∈ T) (k : x ≠ y) :
    0 < P.sep x y := by
  apply norm_pos_iff.mpr
  intro h
  exact k ((P.apply_loc q p).symm.trans (h ▸ P.center y q))

public lemma gap (p : x ∈ T) (q : y ∈ T) (v : z ∈ Renorm.disk) :
    P.sep (P.chart y z) x ≤ P.sep x y + ‖z‖ := by
  have a := P.bij y q
  apply disk_gap (f:=P.loc x ∘ P.chart y) _ _ _ (P.loc_mem q p) v
  · exact fun w m ↦ (P.loc_analytic p _ (a.bij.mapsTo m)).comp (a.analytic w m)
  · exact fun _ m ↦ P.loc_mem p (a.bij.mapsTo m)
  rw [comp_apply,P.apply_loc q p,P.loc_self p]

end Coordinates

end Induced

end
end MandelbrotArea.Periods.Surgery
