import Triangle
import Even

open Set MeasureTheory
open scoped Classical
namespace Dicey
noncomputable section


/-- Canonical model: orient once by an arbitrary numbering of the players. -/
abbrev Wire (V : Type) [Fintype V] :=
  {x : V × V // Fintype.equivFin V x.1 < Fintype.equivFin V x.2}

def complete (V : Type) [Fintype V] : Network (Wire V) V where
  l e := e.val.1
  r e := e.val.2
  different e h := e.property.ne (congrArg _ h)

variable (V : Type) [Fintype V]

theorem one_die (i j : V) (h : i≠j) : ∃! e, (complete V).edge e i j := by
  have aux (x y : V) (u : Fintype.equivFin V x < Fintype.equivFin V y)
      (e : Wire V) (w : (complete V).edge e x y) : e.val=(x,y) := by
    rcases w with p|p
    · exact Prod.ext p.1 p.2
    · have k := e.property
      change e.val.1=y ∧ e.val.2=x at p
      rw [p.1,p.2] at k
      exact False.elim (u.not_gt k)
  rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne h) with q|q
  · exact ⟨⟨(i,j),q⟩,.inl ⟨rfl,rfl⟩,fun e w => Subtype.ext (aux i j q e w)⟩
  · exact ⟨⟨(j,i),q⟩,.inr ⟨rfl,rfl⟩,fun e w => Subtype.ext (aux j i q e w.symm)⟩

theorem complete_full : (complete V).full := fun i j h => (one_die V i j h).exists

def pairCode : V ⊕ (Wire V × Bool) → V × V
  | .inl i => (i,i)
  | .inr (e,false) => e.val
  | .inr (e,true) => e.val.swap

lemma pairCode_bij : Function.Bijective (pairCode V) := by
  constructor
  · have asymm (e f : Wire V) : e.val ≠ f.val.swap := by
      intro h
      have p := e.property
      rw [h] at p
      exact f.property.not_gt p
    rintro (i|⟨e,b⟩) (j|⟨f,c⟩)
    · simp [pairCode]
    · cases c <;> intro h <;> exfalso <;> apply (complete V).different f
      · exact (congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)
      · exact (congrArg Prod.snd h).symm.trans (congrArg Prod.fst h)
    · cases b <;> intro h <;> exfalso <;> apply (complete V).different e
      · exact (congrArg Prod.fst h).trans (congrArg Prod.snd h).symm
      · exact (congrArg Prod.snd h).trans (congrArg Prod.fst h).symm
    · cases b <;> cases c
      · intro h; rw [Subtype.ext (show e.val=f.val from h)]
      · exact fun h => False.elim (asymm e f h)
      · exact fun h => False.elim (asymm f e h.symm)
      · intro h; rw [Subtype.ext (show e.val=f.val from congrArg Prod.swap h)]
  · rintro ⟨i,j⟩
    by_cases h : i=j
    · exact ⟨.inl i,by simp [pairCode,h]⟩
    rcases complete_full V i j h with ⟨e,p|p⟩
    · exact ⟨.inr (e,false),Prod.ext p.1 p.2⟩
    · exact ⟨.inr (e,true),Prod.ext p.2 p.1⟩

lemma wire_count :
    Fintype.card V + Fintype.card (Wire V) * 2 = Fintype.card V * Fintype.card V := by
  simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool] using
    Fintype.card_congr (Equiv.ofBijective _ (pairCode_bij V))

abbrev Five := Triple (Option (Fin 0))

theorem refutation :
    Fintype.card Five = 5 ∧ Fintype.card (Wire Five) = 10 ∧
      ∃ r, Root r ∧ ∃ s, Legal (complete Five) s ∧ value s = 2476019/17804000 ∧
        beta r/2 < value s := by
  have p : Fintype.card Five = 5 := by simp [Five,Triple]
  have q := wire_count Five
  simp only [p] at q
  obtain ⟨r,hr⟩ := unique_root.exists
  exact ⟨p,by omega,r,hr,five _ (complete_full Five) hr⟩

def triangleGraph : Network (Fin 3) (Triple (Fin 0)) :=
  ⟨fun e => .inl e, fun e => .inl (e+1), by decide⟩

theorem triangle_exact {r : ℝ} (hr : Root r) :
    IsGreatest {v : ℝ | ∃ s, Legal triangleGraph s ∧ value s=v} (beta r) := by
  apply triangle _ _ hr
  unfold Network.full Network.edge triangleGraph
  decide

end
#print axioms one_die
#print axioms wire_count
#print axioms refutation
#print axioms triangle_exact
end Dicey
