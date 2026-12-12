import Corners
import TriangleBound

open Set MeasureTheory
open scoped Classical
namespace Dicey
noncomputable section


def Mix.weight (a : Mix) (x : Bool) : ℝ := if x then a.p else 1-a.p
lemma Mix.range (a : Mix) (x : Bool) : a.weight x ∈ Icc (0:ℝ) 1 := by
  have := a.lo; have := a.hi
  cases x <;> simp only [weight,mem_Icc,Bool.false_eq_true,↓reduceIte] <;> constructor <;> linarith

lemma Mix.mono (a : Mix) {f g : Bool → ℝ} (h : ∀ x, f x ≤ g x) :
    a.mean f ≤ a.mean g :=
  add_le_add (mul_le_mul_of_nonneg_left (h _) a.lo)
    (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr a.hi))

lemma Mix.const (a : Mix) (r : ℝ) : a.mean (fun _ => r) = r := by unfold mean; ring

def pay (A : Set Corner) : Corner → ℝ := A.indicator 1

def exp3 (a b c : Mix) (f : Corner → ℝ) : ℝ :=
  c.mean fun z => b.mean fun y => a.mean fun x => f (x,y,z)

def mass (a b c : Mix) (A : Set Corner) : ℝ := exp3 a b c (pay A)

variable (a b c : Mix)

lemma mass_mono {A B : Set Corner} (h : A ⊆ B) : mass a b c A ≤ mass a b c B := by
  unfold mass exp3
  apply c.mono; intro z; apply b.mono; intro y; apply a.mono; intro x
  by_cases u : (x,y,z) ∈ A
  · simp [pay,u,h u]
  · simp [pay,u,indicator]; split <;> norm_num

lemma atom_mass (u : Corner) :
    mass a b c {u} = a.weight u.1 * b.weight u.2.1 * c.weight u.2.2 := by
  rcases u with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> simp [mass,exp3,pay,indicator,Mix.mean,Mix.weight] <;> ring

set_option maxHeartbeats 1000000 in
lemma far_mass (u : Corner) :
    mass a b c {v | Far u v} = 1-a.weight u.1*b.weight u.2.1-a.weight u.1*c.weight u.2.2-
      b.weight u.2.1*c.weight u.2.2+2*a.weight u.1*b.weight u.2.1*c.weight u.2.2 := by
  rcases u with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;>
    simp [mass,exp3,pay,indicator,Mix.mean,Mix.weight,Far] <;> ring

theorem thin {A B : Set Corner} (h : Away A B) (one : A.Subsingleton) {r : ℝ}
    (hr : Root r) (ha : beta r < mass a b c A) : mass a b c B ≤ beta r := by
  obtain ⟨u,hu⟩ : A.Nonempty := by
    by_contra e
    rw [Set.not_nonempty_iff_eq_empty.mp e] at ha
    simp [mass,exp3,pay,Mix.mean] at ha
    linarith [quarter hr]
  have eq : A={u} := one.eq_singleton_of_mem hu
  rw [eq,atom_mass] at ha
  have hb : B ⊆ {v | Far u v} := fun v hv => h u hu v hv
  apply (mass_mono a b c hb).trans
  rw [far_mass]
  exact singleton_numeric hr (a.range _) (b.range _) (c.range _) ha

end
#print axioms far_mass
#print axioms thin
end Dicey
