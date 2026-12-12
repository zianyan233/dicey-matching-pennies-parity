import Dice

open Set MeasureTheory
open scoped Classical
namespace Dicey
noncomputable section

def poly (a : ℝ) := a^3-3*a+1
def Root (a : ℝ) := a ∈ Icc (0:ℝ) 1 ∧ poly a = 0
def beta (a : ℝ) := 3*a^2-2*a^3
def gain : ℝ := 2476019/17804000

theorem decreasing : StrictAntiOn poly (Icc 0 1) := by
  intro x hx y hy lt
  have hx' := hx.1
  have hy' := hy.2
  have h₁ := mul_nonneg hx' (sub_nonneg.mpr lt.le)
  have h₂ := mul_nonneg (sub_nonneg.mpr hy') (show 0 ≤ y from hx'.trans lt.le)
  have h₃ := mul_pos (sub_pos.mpr (lt.trans_le hy')) (show 0 < 1+x by linarith)
  have h₄ : 0 < 3-(x^2+x*y+y^2) := by nlinarith
  have h₅ := mul_pos (sub_pos.mpr lt) h₄
  unfold poly
  nlinarith only [h₅]

theorem unique_root : ∃! a : ℝ, Root a := by
  have hc : Continuous poly := by unfold poly; fun_prop
  obtain ⟨a,ha,h⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1) hc.continuousOn
    (show (0:ℝ) ∈ Icc (poly 1) (poly 0) by norm_num [poly,mem_Icc])
  exact ⟨a,⟨ha,h⟩,fun _ k => decreasing.injOn k.1 ha (k.2.trans h.symm)⟩

lemma balance {a : ℝ} (h : Root a) : beta a = (1-a)^3 := by
  have k := h.2
  unfold poly at k
  unfold beta
  linarith

theorem gap {a : ℝ} (h : Root a) :
    (4696141919:ℝ)/569728000000000 < gain-beta a/2 := by
  let r : ℝ := 1389/4000
  have e : poly r = 7826869/64000000000 := by norm_num [poly,r]
  have hr : r < a := by
    by_contra! k
    have u := decreasing.antitoneOn h.1 (show r ∈ Icc (0:ℝ) 1 by norm_num [r,mem_Icc]) k
    rw [e,h.2] at u; norm_num at u
  have u : (1-a)^3 < (1-r)^3 :=
    pow_lt_pow_left₀ (by linarith) (sub_nonneg.mpr h.1.2) (by decide)
  rw [balance h]
  unfold gain; unfold r at u
  linarith only [u]

theorem beats {a : ℝ} (h : Root a) : beta a/2 < gain := by linarith [gap h]

end
#print axioms decreasing
#print axioms unique_root
#print axioms balance
#print axioms gap
#print axioms beats
end Dicey
