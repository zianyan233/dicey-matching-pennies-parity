import Finner

open Set MeasureTheory
open scoped Classical
namespace Dicey
noncomputable section

/-- A weighted two-point law, allowing zero weights or coincident points. -/
structure Mix where
  p : ℝ
  lo : 0 ≤ p
  hi : p ≤ 1
  roll : Bool → ℝ

def Mix.mean (a : Mix) (f : Bool → ℝ) := a.p*f true + (1-a.p)*f false
def Mix.take (a : Mix) (f : ℝ → ℝ) := a.mean fun b => f (a.roll b)

lemma Mix.deterministic (x : ℝ) (f : ℝ → ℝ) :
    (Mix.mk 1 zero_le_one le_rfl (fun _ => x)).take f = f x := by simp [Mix.take,Mix.mean]

/-- Strict simultaneous positivity of two expectations can be retained
on two atoms, without compactness or closed-image hypotheses. -/
theorem two_points (f g : ℝ → ℝ) (m : Measurable f) (u : Integrable f die)
    (v : Integrable g die) (h : 0 < ∫ x, f x ∂die) (k : 0 < ∫ x, g x ∂die) :
    ∃ a : Mix, 0 < a.take f ∧ 0 < a.take g := by
  by_contra! bad
  let A := {x | 0 < f x}
  have mA : MeasurableSet A := measurableSet_lt measurable_const m
  have non (x) (hx : x ∈ A) : g x ≤ 0 := by
    rw [← Mix.deterministic x g]
    apply bad
    rw [Mix.deterministic]; exact hx
  have non' (x) (hx : x ∈ Aᶜ) : f x ≤ 0 := le_of_not_gt hx
  have cross (x) (hx : x ∈ A) (y) (hy : y ∈ Aᶜ) : f x * g y ≤ g x * f y := by
    by_contra! step
    have fx : 0 < f x := hx
    have gx := non x hx
    have fy := non' y hy
    have gy : 0 < g y := pos_of_mul_pos_right
      (lt_of_le_of_lt (mul_nonneg_of_nonpos_of_nonpos gx fy) step) fx.le
    let d := (f x-g x)+(g y-f y)
    have dp : 0 < d := by unfold d; linarith
    let p := (g y-f y)/d
    have pp : 0 ≤ p := div_nonneg (by linarith) dp.le
    have pq : p ≤ 1 := by rw [show p=(g y-f y)/d from rfl,div_le_iff₀ dp]; unfold d; linarith
    let a : Mix := ⟨p,pp,pq,fun b => if b then x else y⟩
    have val (F : ℝ → ℝ) : a.take F = ((g y-f y)*F x+(f x-g x)*F y)/d := by
      simp only [a,Mix.take,Mix.mean,p,if_true,Bool.false_eq_true,if_false]
      field_simp
      unfold d; ring
    have good : 0 < a.take f := by
      rw [val]; apply div_pos _ dp; linarith only [step]
    have good' : 0 < a.take g := by
      rw [val]; apply div_pos _ dp; linarith only [step]
    exact (not_lt.mpr (bad a good)) good'
  have stage (y) (hy : y ∈ Aᶜ) :
      (∫ x in A, f x ∂die)*g y ≤ (∫ x in A, g x ∂die)*f y := by
    rw [← integral_mul_const, ← integral_mul_const]
    exact setIntegral_mono_on (u.mul_const _).integrableOn (v.mul_const _).integrableOn
      mA (fun x hx => cross x hx y hy)
  have final : (∫ x in A, f x ∂die)*(∫ y in Aᶜ, g y ∂die) ≤
      (∫ x in A, g x ∂die)*(∫ y in Aᶜ, f y ∂die) := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact setIntegral_mono_on (v.const_mul _).integrableOn (u.const_mul _).integrableOn
      mA.compl stage
  rw [←integral_add_compl mA u] at h
  rw [←integral_add_compl mA v] at k
  have neg : (∫ x in A, g x ∂die) ≤ 0 := setIntegral_nonpos mA non
  have pos : 0 < ∫ x in A, f x ∂die := by
    have h' : (∫ x in Aᶜ, f x ∂die) ≤ 0 := setIntegral_nonpos mA.compl non'
    linarith
  linarith only [mul_nonpos_of_nonpos_of_nonneg neg h.le,mul_pos pos k,final]

lemma retain {f g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) {b : ℝ}
    (h : b < ∫ x, f x ∂die) (k : b < ∫ x, g x ∂die) :
    ∃ a : Mix, b < a.take f ∧ b < a.take g := by
  have pos {u : ℝ → ℝ} (hu : Nice u) (p : b < ∫ x, u x ∂die) :
      0 < ∫ x, u x - b ∂die := by
    rw [integral_sub (hu.integrable die) (integrable_const _)]
    simpa using sub_pos.mpr p
  obtain ⟨a,ha,ka⟩ := two_points (fun x => f x - b) (fun x => g x - b)
    (hf.meas.sub measurable_const) ((hf.integrable die).sub (integrable_const _))
    ((hg.integrable die).sub (integrable_const _)) (pos hf h) (pos hg k)
  refine ⟨a,?_⟩
  unfold Mix.take Mix.mean at *
  constructor <;> linarith

end
#print axioms two_points
#print axioms retain
end Dicey
