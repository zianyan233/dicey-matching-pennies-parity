import Compress

open Set MeasureTheory
open scoped Classical
namespace Dicey
noncomputable section

variable {n : ℕ}

def expect (F : X (n+1) → ℝ) (x : ℝ) := ∫ y, F (put x y) ∂cubes (Fin n)

lemma nice_expect {F : X (n+1) → ℝ} (h : Nice F) : Nice (expect F) := by
  constructor
  · exact (h.compose mput).meas.stronglyMeasurable.integral_prod_right'
      (ν:=cubes (Fin n)) |>.measurable
  · exact fun x => integral_nonneg fun _ => h.lo _
  · exact fun x => (h.compose (mput.comp (measurable_prodMk_left (x:=x)))).bounded _

lemma outer {F : X (n+1) → ℝ} (h : Nice F) :
    (∫ x, F x ∂cubes (Fin (n+1))) = ∫ x, expect F x ∂die := by
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => die) 0).symm
  unfold cubes
  rw [← e.integral_comp']
  simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero, Equiv.coe_fn_mk]
  exact integral_prod _ ((h.compose mput).integrable _)

def slice (a : Mix) (F : X (n+1) → ℝ) (y : X n) := a.take fun x => F (put x y)

lemma nice_slice (a : Mix) {F : X (n+1) → ℝ} (h : Nice F) : Nice (slice a F) := by
  have h' (x : ℝ) := h.compose (mput.comp (measurable_prodMk_left (x:=x)))
  have r := sub_nonneg.mpr a.hi
  constructor
  · exact (measurable_const.mul (h' _).meas).add (measurable_const.mul (h' _).meas)
  · exact fun _ => add_nonneg (mul_nonneg a.lo (h.lo _)) (mul_nonneg r (h.lo _))
  · intro x
    exact (add_le_add (mul_le_mul_of_nonneg_left (h.hi _) a.lo)
      (mul_le_mul_of_nonneg_left (h.hi _) r)).trans (by linarith)

lemma integrate_slice (a : Mix) {F : X (n+1) → ℝ} (h : Nice F) :
    (∫ y, slice a F y ∂cubes (Fin n)) = a.take (expect F) := by
  have u (x : ℝ) : Integrable (fun y => F (put x y)) (cubes (Fin n)) :=
    (h.compose (mput.comp (measurable_prodMk_left (x:=x)))).integrable _
  unfold slice Mix.take Mix.mean expect
  rw [integral_add ((u _).const_mul _) ((u _).const_mul _),
    integral_const_mul,integral_const_mul]

theorem compress {F G : X (n+1) → ℝ} (hf : Nice F) (hg : Nice G) {b : ℝ}
    (h : b < ∫ x, F x ∂cubes (Fin (n+1))) (k : b < ∫ x, G x ∂cubes (Fin (n+1))) :
    ∃ a : Mix, (b < ∫ y, slice a F y ∂cubes (Fin n)) ∧
      (b < ∫ y, slice a G y ∂cubes (Fin n)) := by
  rw [outer hf] at h
  rw [outer hg] at k
  obtain ⟨a,p,q⟩ := retain (nice_expect hf) (nice_expect hg) h k
  exact ⟨a,by rw [integrate_slice a hf]; exact p,by rw [integrate_slice a hg]; exact q⟩

end
#print axioms outer
#print axioms compress
end Dicey
