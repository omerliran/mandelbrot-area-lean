module

public import MandelbrotArea.TileGrowthTwins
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
# Large tiles with further branches at arbitrarily high levels
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

variable {P Q : Set ℂ}

public lemma subset_parent (h : Level c q U V) (g : Level c n P Q) (d : q ∣ n)
    (i : ℕ) : tile c n P (i+1) ⊆ tile c q U (i%q+1) := by
  rintro _ ⟨x,H,rfl⟩
  have y : (quad c)^[i] x ∈ tile c q U (i%q) :=
    tile_mod (i:=i) ⟨_,levels_nested h g d H,rfl⟩
  rw [iterate_succ_apply']
  exact follows _ y

public lemma contact_after (h : Level c q U V) (i j : Fin q) (d : i ≠ j)
    (a : x ∈ tile c q U (i.val+1)) (b : x ∈ tile c q U (j.val+1)) :
    point c x q = x := by
  refine point_contact h (Nat.mod_lt _ h.pos) (Nat.mod_lt _ h.pos) ?_
    (tile_mod a) (tile_mod b)
  intro e
  have u : i.val ≡ j.val [MOD q] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) e
  exact d (Fin.ext (u.eq_of_lt_of_lt i.isLt j.isLt))

public structure BranchTile (c : ℂ) (t : ℝ) where
  period : ℕ
  src : Set ℂ
  dst : Set ℂ
  level : Level c period src dst
  index : Fin period
  wide : t < width c period src index.val
  many : Many c t period index.val

namespace BranchTile

@[expose] public def region (a : BranchTile c t) :=
  tile c a.period a.src (a.index.val+1)

public lemma compact (a : BranchTile c t) : IsCompact a.region :=
  tile_compact a.level _

public lemma connected (a : BranchTile c t) : IsConnected a.region :=
  tile_conn a.level _

public lemma in_tower (a : BranchTile c t) : a.region ⊆ tower c a.period a.src :=
  fun _ h ↦ ⟨_,Nat.mod_lt _ a.level.pos,tile_mod h⟩

public lemma start (s : InfiniteReturns c)
    (w : ∀ᶠ q : ℕ in atTop, ∀ U V, Level c q U V → 1/2 < fraction c q U t) :
    Nonempty (BranchTile c t) := by
  obtain ⟨q,U,V,h,_,_,i,_,_,⟨_,p,F⟩,_⟩ := (first_many s w).refine s (Or.inl rfl)
  exact ⟨⟨q,U,V,h,i,p,F⟩⟩

end BranchTile

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
