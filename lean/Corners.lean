import Compress

open MeasureTheory Set
namespace Dicey
noncomputable section
abbrev Corner := Bool × Bool × Bool

/-- No two coordinates coincide simultaneously. -/
abbrev Far (x y : Corner) :=
  (x.1≠y.1 ∨ x.2.1≠y.2.1) ∧ (x.1≠y.1 ∨ x.2.2≠y.2.2) ∧
    (x.2.1≠y.2.1 ∨ x.2.2≠y.2.2)

def Away (A B : Set Corner) := ∀ x ∈ A, ∀ y ∈ B, Far x y

lemma Away.symm {A B : Set Corner} (h : Away A B) : Away B A := by
  intro x hx y hy
  have t := h y hy x hx
  exact ⟨t.1.imp Ne.symm Ne.symm,t.2.1.imp Ne.symm Ne.symm,t.2.2.imp Ne.symm Ne.symm⟩

abbrev cage (x y : Corner) := Finset.univ.filter (fun z => Far x z ∧ Far y z)

abbrev sep (x y : Corner) (f : Corner → Bool) :=
  f x=f y ∧ ∀ z : Corner, Far x z → Far y z → f z ≠ f x

theorem cage_card : ∀ x y : Corner, x ≠ y → (cage x y).card ≤ 2 := by decide

local instance decSep (x y : Corner) (f : Corner → Bool) : Decidable (sep x y f) := by
  unfold sep Far
  infer_instance

theorem coordinate : ∀ x y : Corner, x ≠ y →
    cage x y = ∅ ∨ sep x y Prod.fst ∨ sep x y (fun z => z.2.1) ∨ sep x y (fun z => z.2.2) := by
  decide

def Stripe (A B : Set Corner) (f : Corner → Bool) :=
  ∃ b, (∀ x ∈ A, f x=b) ∧ (∀ x ∈ B, f x≠b)

theorem separated {A B : Set Corner} (h : Away A B)
    (ha : A.Nontrivial) (hb : B.Nontrivial) :
    Stripe A B Prod.fst ∨ Stripe A B (fun z => z.2.1) ∨ Stripe A B (fun z => z.2.2) := by
  obtain ⟨x,hx,y,hy,d⟩ := ha
  obtain ⟨u,hu,v,hv,e⟩ := hb
  have held (z) (hz : z ∈ A) : z ∈ cage u v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm u hu z hz,h.symm v hv z hz⟩
  have inc : ({x,y} : Finset Corner) ⊆ cage u v := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact held _ hx
    · exact held _ hy
  have eq : ({x,y} : Finset Corner) = cage u v :=
    Finset.eq_of_subset_of_card_le inc ((cage_card u v e).trans (Finset.card_pair d).ge)
  have make (f : Corner → Bool) (k : sep x y f) : Stripe A B f := by
    refine ⟨f x,?_,fun z hz => k.2 z (h x hx z hz) (h y hy z hz)⟩
    intro z hz
    have p := held z hz
    rw [←eq,Finset.mem_insert,Finset.mem_singleton] at p
    exact p.elim (congrArg f) (fun a => (congrArg f a).trans k.1.symm)
  have uxy : u ∈ cage x y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h x hx u hu,h y hy u hu⟩
  have valid := (coordinate x y d).resolve_left (Finset.nonempty_iff_ne_empty.mp ⟨u,uxy⟩)
  exact valid.imp (make _) (Or.imp (make _) (make _))

end
#print axioms cage_card
#print axioms coordinate
#print axioms separated
end Dicey
