import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set
open scoped BigOperators
namespace Dicey

noncomputable section
open scoped Classical

/-- Uniform on the unit interval. The open left endpoint has zero mass. -/
def die : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsProbabilityMeasure die where
  measure_univ := by simp [die,Real.volume_Ioc]

def cubes (E : Type) [Fintype E] := Measure.pi (fun _ : E => die)
instance (E : Type) [Fintype E] : IsProbabilityMeasure (cubes E) := by
  unfold cubes; infer_instance

lemma die_left {a : ℝ} (h : 0 ≤ a) (k : a ≤ 1) : die.real (Iic a)=a := by
  unfold die
  rw [Measure.real_def,Measure.restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic,
    inf_eq_right.mpr k,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal h]

lemma die_right {a : ℝ} (h : 0 ≤ a) (k : a ≤ 1) : die.real (Ioi a)=1-a := by
  rw [←compl_Iic,measureReal_compl measurableSet_Iic,die_left h k]
  simp [Measure.real_def]

variable {E V A : Type}

/-- A coordinate for each die, read only at the two distinct ends. -/
structure Network (E V : Type) where
  l : E → V
  r : E → V
  different : ∀ e, l e ≠ r e

def Network.inc (g : Network E V) (e : E) (i : V) := g.l e=i ∨ g.r e=i
def Network.edge (g : Network E V) (e : E) (i j : V) :=
  (g.l e=i ∧ g.r e=j) ∨ (g.l e=j ∧ g.r e=i)
def Network.full (g : Network E V) := ∀ i j, i≠j → ∃ e, g.edge e i j

lemma Network.picks (g : Network E V) (h : g.full) (s t : A → V)
    (distinct : ∀ a, s a ≠ t a)
    (apart : ∀ a b, ((s a=s b ∧ t a=t b) ∨ (s a=t b ∧ t a=s b)) → a=b) :
    ∃ d : A ↪ E, ∀ a, g.inc (d a) (s a) ∧ g.inc (d a) (t a) := by
  choose d hd using fun a => h _ _ (distinct a)
  have hi : Function.Injective d := by
    intro a b eq
    have u := hd a
    rw [eq] at u
    have v := hd b
    apply apart
    unfold Network.edge at u v
    rcases u with ⟨u,w⟩|⟨u,w⟩ <;> rcases v with ⟨v,z⟩|⟨v,z⟩
    · exact .inl ⟨u.symm.trans v,w.symm.trans z⟩
    · exact .inr ⟨u.symm.trans v,w.symm.trans z⟩
    · exact .inr ⟨w.symm.trans z,u.symm.trans v⟩
    · exact .inl ⟨w.symm.trans z,u.symm.trans v⟩
  refine ⟨⟨d,hi⟩,fun a => ?_⟩
  rcases hd a with ⟨u,w⟩|⟨u,w⟩
  · exact ⟨.inl u,.inr w⟩
  · exact ⟨.inr w,.inl u⟩

/-- Winning events for the two choices of the Devil. -/
def allH (s : V → Set (E → ℝ)) : Set (E → ℝ) := {x | ∀ v, x ∈ s v}
def allT (s : V → Set (E → ℝ)) : Set (E → ℝ) := {x | ∀ v, x ∉ s v}

/-- A strategy specifies the event on which each player plays Heads.
Players may use all their incident rolls and no other data. -/
def Legal (g : Network E V) (s : V → Set (E → ℝ)) :=
  (∀ i, MeasurableSet (s i)) ∧ ∀ i (x y : E → ℝ), (∀ e, g.inc e i → x e = y e) →
    (x ∈ s i ↔ y ∈ s i)

def value [Fintype E] (s : V → Set (E → ℝ)) :=
  min ((cubes E).real (allH s)) ((cubes E).real (allT s))

def box (d : A ↪ E) (s : A → Set ℝ) : Set (E → ℝ) := {x | ∀ a, x (d a) ∈ s a}

theorem box_measure [Fintype E] [Fintype A] (d : A ↪ E) (s : A → Set ℝ) :
    (cubes E).real (box d s) = ∏ a, die.real (s a) := by
  let t : E → Set ℝ := Function.extend d s (fun _ => univ)
  have ran (a : A) : t (d a) = s a := d.injective.extend_apply _ _ a
  have out (e) (h : e ∉ range d) : t e = univ := Function.extend_apply' _ _ e h
  have h : box d s = univ.pi t := by
    ext x
    rw [mem_univ_pi]
    constructor
    · intro k e
      by_cases he : e ∈ range d
      · obtain ⟨a,rfl⟩ := he
        rw [ran]; exact k a
      · rw [out e he]; trivial
    · intro k a
      rw [←ran]; exact k _
  rw [h,cubes,Measure.real_def,Measure.pi_pi,ENNReal.toReal_prod]
  symm
  apply Fintype.prod_of_injective d d.injective
  · intro e he; simp [out e he]
  · intro a; rw [ran,Measure.real_def]

lemma box_meas [Fintype A] (d : A ↪ E) {s : A → Set ℝ}
    (m : ∀ a, MeasurableSet (s a)) : MeasurableSet (box d s) := by
  have h : box d s = ⋂ a, (fun x : E → ℝ => x (d a)) ⁻¹' s a := by ext; simp [box]
  rw [h]; exact MeasurableSet.iInter fun a => (m a).preimage (measurable_pi_apply _)

end
#print axioms die_left
#print axioms die_right
#print axioms Network.picks
#print axioms box_measure
end Dicey
