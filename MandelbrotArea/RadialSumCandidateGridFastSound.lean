module

public import MandelbrotArea.RadialSumCandidateGridTranslated
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The fast orbit checker implies the adaptive enclosure test
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid.Blocks

namespace Fast

variable {h w b : ℕ}

private lemma mag_eq (x w : ℕ) : mag w x = ((x:ℤ)-w).natAbs := by
  change x-w+(w-x) = _
  omega

private lemma amp_eq (x y : ℕ) : amplifier x y = x+y+max x y := by
  change x+y+x+(y-x) = _
  omega

private lemma div_eq (x y : ℕ) : Nat.div x y = x/y := rfl

set_option maxHeartbeats 1000000 in
public lemma accepted {n r cx cy x y d e k m u v t : ℕ} (a : b = L h^2) (f : w = 2*b)
    (q : walk h r (L h) b w cx cy n x y d e k m u v t = true) :
    Adaptive.visit h (decode w cx cy) r (recover w x y d e k m u v t) n = true := by
  induction n generalizing x y d e k m u v t with
  | zero => exact q
  | succ n ih =>
    simp only [walk,Bool.and_eq_true,Nat.ble_eq,and_assoc,Nat.mul_eq,Nat.add_eq,div_eq] at q
    obtain ⟨g,s,hx,hy,hd,he,hk,hm,p⟩ := q
    rw [Adaptive.visit,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    refine ⟨⟨g,?_⟩,?_⟩
    · rw [a,mag_eq,mag_eq,← sq,← sq] at s
      exact s
    have ip := ih p
    rw [recover,square_add hx hy,scale_add f hd he,scale f hk hm] at ip
    simp only [amp_eq,mag_eq] at ip
    simpa only [recover,Adaptive.Frame.advance,State.step,Adaptive.bound,Adaptive.speed,
      Adaptive.size,decode,Nat.add_assoc] using ip

public theorem run_sound (h : ℕ) : Sound (fun _ ↦ True) h (run h) := by
  intro p g
  apply adaptive_sound h p
  simp only [run,Nat.mul_eq,Nat.add_eq,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨x,y⟩,q⟩ := g
  have a := accepted (by rw [sq]) rfl q
  have c : decode (2*(L h*L h)) (p.c.x+↑(2*(L h*L h))).toNat
      (p.c.y+↑(2*(L h*L h))).toNat = p.c := by
    simp only [decode,Int.toNat_of_nonneg (show 0 ≤ p.c.x+↑(2*(L h*L h)) by omega),
      Int.toNat_of_nonneg (show 0 ≤ p.c.y+↑(2*(L h*L h)) by omega), add_sub_cancel_right]
  have b : decode (2*(L h*L h)) (L h+2*(L h*L h)) (2*(L h*L h)) = unit h := by
    simp only [decode,unit,Int.natCast_add,add_sub_cancel_right,sub_self]
  rw [recover,c,b] at a
  exact a

end Fast

end Candidate.Grid.Blocks

end
end MandelbrotArea.Periods.RadialSum
