import Dice

open Set MeasureTheory
open scoped Classical
namespace Dicey
noncomputable section

/-- Bounded measurable factors on an arbitrary measurable domain. -/
structure Nice {S : Type} [MeasurableSpace S] (f : S → ℝ) : Prop where
  meas : Measurable f
  lo : ∀ x, 0 ≤ f x
  hi : ∀ x, f x ≤ 1

namespace Nice
variable {S V : Type} [MeasurableSpace S] {f : S → ℝ}

lemma integrable (h : Nice f) (μ : Measure S) [IsFiniteMeasure μ] : Integrable f μ := by
  apply (integrable_const (1:ℝ)).mono' h.meas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (h.lo x)]; exact h.hi x

lemma squared (h : Nice f) : Nice (fun x => f x ^ 2) where
  meas := h.meas.pow_const _
  lo x := sq_nonneg _
  hi x := by simpa only [one_pow] using pow_le_pow_left₀ (h.lo x) (h.hi x) 2

lemma compose {A : Type} [MeasurableSpace A] (h : Nice f) {v : A → S} (m : Measurable v) :
    Nice (fun x => f (v x)) := ⟨h.meas.comp m,fun _ => h.lo _,fun _ => h.hi _⟩

lemma product [Fintype V] {F : V → S → ℝ} (h : ∀ i, Nice (F i)) :
    Nice (fun x => ∏ i, F i x) where
  meas := Finset.measurable_fun_prod _ fun i _ => (h i).meas
  lo x := Finset.prod_nonneg fun i _ => (h i).lo x
  hi x := Finset.prod_le_one (fun i _ => (h i).lo x) (fun i _ => (h i).hi x)

lemma bounded (h : Nice f) (μ : Measure S) [IsProbabilityMeasure μ] :
    (∫ x, f x ∂μ) ≤ 1 := by
  simpa using integral_mono (h.integrable μ) (integrable_const (1:ℝ)) h.hi

end Nice

def rms (f : ℝ → ℝ) := Real.sqrt (∫ t, f t ^ 2 ∂die)

lemma cs {f g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) :
    (∫ t, f t * g t ∂die) ≤ rms f * rms g := by
  have lp {p : ℝ → ℝ} (h : Nice p) : MemLp p (ENNReal.ofReal 2) die := by
    apply MemLp.of_bound h.meas.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (h.lo t)]; exact h.hi t
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hf.lo) (Filter.Eventually.of_forall hg.lo) (lp hf) (lp hg)
  simpa only [rms,Real.sqrt_eq_rpow,Real.rpow_two] using hh

lemma rms_const (a : ℝ) (h : 0 ≤ a) : rms (fun _ => a) = a := by
  simp [rms,Real.sqrt_sq h]

variable {V : Type} [Fintype V]

/-- Eliminate one die. Only its two endpoints can have nonconstant factors. -/
theorem peel (f : V → ℝ → ℝ) (h : ∀ i, Nice (f i)) (l r : V) (ne : l≠r)
    (off : ∀ i, i≠l → i≠r → ∀ a b, f i a=f i b) :
    (∫ t, ∏ i, f i t ∂die) ≤ ∏ i, rms (f i) := by
  let J := (Finset.univ.erase l).erase r
  have split (v : V → ℝ) : ∏ i, v i = v l * v r * ∏ j ∈ J, v j := by
    have mr : r ∈ (Finset.univ.erase l) := Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ _⟩
    rw [mul_assoc,Finset.mul_prod_erase _ _ mr,Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  have constant (i) (k : i∈J) : f i = fun _ => f i 0 :=
    funext fun t => off i (Finset.mem_erase.mp (Finset.mem_erase.mp k).2).1
      (Finset.mem_erase.mp k).1 t 0
  let R := ∏ j ∈ J, f j 0
  have h1 (t : ℝ) : ∏ i, f i t = f l t * f r t * R := by
    rw [split];congr 1
    exact Finset.prod_congr rfl fun i k => congrFun (constant i k) t
  have h2 : ∏ i, rms (f i) = rms (f l) * rms (f r) * R := by
    rw [split]; congr 1
    apply Finset.prod_congr rfl
    intro i k
    exact (congrArg rms (constant i k)).trans (rms_const _ ((h i).lo _))
  simp_rw [h1]
  rw [integral_mul_const,h2]
  exact mul_le_mul_of_nonneg_right (cs (h l) (h r)) (Finset.prod_nonneg fun i _ => (h i).lo _)

end
#print axioms peel
end Dicey
