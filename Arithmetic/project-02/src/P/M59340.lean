module

public import P.M40620
public import P.M12880

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w266426

variable {A B ι κ : Type}

def w409081 (e : v879065 A) (ψ : A → ∀ l, e.X l) : Prop :=
  ∀ ω z, e.T ω z = haveI := Classical.propDecidable (z = ψ ω); if z = ψ ω then 1 else 0

theorem w902857 {e : v879065 A} {ψ : A → ∀ l, e.X l} (h1 : ∀ ω, e.T ω (ψ ω) = 1) (h0 : ∀ ω z, e.T ω z ≠ 0 → z = ψ ω) :
    w409081 e ψ := fun ω z => by
  split_ifs with h
  · rw [h, h1]
  · exact not_not.1 fun w713276 => h (h0 ω z w713276)

theorem w409081.v122109 {e : v879065 A} {ψ : A → ∀ l, e.X l} (h : w409081 e ψ) (ω : A) : e.T ω (ψ ω) = 1 :=
  (h ω _).trans (ite_eq_left rfl)

theorem w409081.eq {e : v879065 A} {ψ : A → ∀ l, e.X l} (h : w409081 e ψ) {ω : A} {z} (hz : e.T ω z ≠ 0) : z = ψ ω :=
  not_not.1 fun w713276 => hz ((h ω z).trans (ite_eq_right w713276))

section tell
variable {e : v879065 A} {ψ : A → ∀ l, e.X l} {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
  (w501155 : ∀ p, A → M p) (q : Q → v297605)

def w716667 (ψ : A → ∀ l, e.X l) (ω : A) : ∀ l, (e.v760593 M w501155 q).X l := Sum.rec (ψ ω) fun p => w501155 p ω

theorem w409081.v760593 (h : w409081 e ψ) : w409081 (e.v760593 M w501155 q) (w716667 M w501155 q ψ) := by
  refine w902857 (fun ω => (ite_eq_left fun _ => rfl).trans (h.v122109 ω)) fun ω z hz => ?_
  have h1 : ∀ p, z (.inr p) = w501155 p ω := not_not.1 fun w713276 => hz (ite_eq_right w713276)
  have h2 := h.eq fun h0 => hz ((ite_eq_left h1).trans h0)
  funext l
  rcases l with l | p
  exacts [congrFun h2 l, h1 p]

theorem w921478 (ω : A) : (e.v760593 M w501155 q).v764731 (w716667 M w501155 q ψ ω) = e.v764731 (ψ ω) :=
  congrArg (· + e.w579066) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)
end tell

section w683382
variable [Fintype ι] {a : ι → v879065 A} {ψ : ∀ i, A → ∀ l, (a i).X l}

open Classical in
def w495694 (a : ι → v879065 A) (ψ : ∀ i, A → ∀ l, (a i).X l) (s : ι × A) : ∀ l, (v879065.w683382 a).X l :=
  Option.rec s.1 fun p => if p.1 = s.1 then some (ψ p.1 s.2 p.2) else none

theorem w786085 (i : ι) (ω : A) (l : (a i).L) : w495694 a ψ (i, ω) (some ⟨i, l⟩) = some (ψ i ω l) :=
  ite_eq_left rfl

theorem w305473 {i j : ι} (h : j ≠ i) (ω : A) (l : (a j).L) : w495694 a ψ (i, ω) (some ⟨j, l⟩) = none :=
  ite_eq_right h

theorem w912492 (h : ∀ i, w409081 (a i) (ψ i)) : w409081 (v879065.w683382 a) (w495694 a ψ) := by
  classical
  refine w902857 (fun ⟨i, ω⟩ => ?_) fun ⟨i, ω⟩ z hz => ?_
  · refine (ite_eq_left rfl).trans ((ite_eq_left fun j l hj => w305473 hj ω l).trans ?_)
    refine (sum_eq_single (ψ i ω) (fun x _ w713276 => ?_) (by simp)).trans
      ((ite_eq_left fun l => w786085 i ω l).trans ((h i).v122109 ω))
    exact ite_eq_right fun hx => w713276 (funext fun l => Option.some.inj ((hx l).symm.trans (w786085 i ω l)))
  · have h1 : z none = i := not_not.1 fun w713276 => hz (ite_eq_right w713276)
    have w922698 := fun h0 => hz ((ite_eq_left h1).trans h0)
    have h2 : ∀ j l, j ≠ i → z (some ⟨j, l⟩) = none := not_not.1 fun w713276 => w922698 (ite_eq_right w713276)
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero fun h0 => w922698 ((ite_eq_left h2).trans h0)
    have h3 : ∀ l, z (some ⟨i, l⟩) = some (x l) := not_not.1 fun w713276 => hx (ite_eq_right w713276)
    obtain rfl := (h i).eq fun h0 => hx ((ite_eq_left h3).trans h0)
    funext l
    rcases l with _ | ⟨j, l⟩
    · exact h1
    · by_cases hj : j = i
      · subst hj
        exact (h3 l).trans (w786085 j ω l).symm
      · exact (h2 j l hj).trans (w305473 hj ω l).symm

theorem w523893 (i : ι) (ω : A) : (v879065.w683382 a).v764731 (w495694 a ψ (i, ω)) = (a i).v764731 (ψ i ω) := by
  classical
  refine (add_zero _).trans ((Fintype.sum_option _).trans ((add_comm _ _).trans (congrArg (· + (a i).w579066) ?_)))
  rw [Fintype.sum_sigma, sum_eq_single i (fun j _ hj => sum_eq_zero fun l _ => ?_) (by simp)]
  · exact sum_congr rfl fun l _ => congrArg (fun o : Option _ => o.elim 0 ((a i).wt l)) (w786085 i ω l)
  · exact congrArg (fun o : Option _ => o.elim 0 ((a j).wt l)) (w305473 hj ω l)

theorem w083281 {i : ι} {ω : A} {s' : ι × A} {l : (a i).L}
    (h : w495694 a ψ (i, ω) (some ⟨i, l⟩) = w495694 a ψ s' (some ⟨i, l⟩)) : i = s'.1 ∧ ψ i ω l = ψ i s'.2 l := by
  obtain ⟨j, ω'⟩ := s'
  obtain rfl : i = j := not_not.1 fun w713276 => by
    cases ((w786085 i ω l).symm.trans h).trans (w305473 w713276 ω' l)
  exact ⟨rfl, Option.some.inj (((w786085 i ω l).symm.trans h).trans (w786085 i ω' l))⟩

theorem w815198 {a' : ι → v879065 A} {ψ' : ∀ i, A → ∀ l, (a' i).X l} {j : ι} {l : (a j).L} {l' : (a' j).L}
    (hl : ∀ ω ω', ψ' j ω l' = ψ' j ω' l' → ψ j ω l = ψ j ω' l) {s s' : ι × A}
    (h : w495694 a' ψ' s (some ⟨j, l'⟩) = w495694 a' ψ' s' (some ⟨j, l'⟩)) :
    w495694 a ψ s (some ⟨j, l⟩) = w495694 a ψ s' (some ⟨j, l⟩) := by
  obtain ⟨i, ω⟩ := s
  obtain ⟨i', ω'⟩ := s'
  by_cases hi : j = i
  · subst hi
    obtain ⟨rfl, h2⟩ : j = i' ∧ _ := w083281 h
    exact (w786085 j ω l).trans ((congrArg some (hl _ _ h2)).trans (w786085 j ω' l).symm)
  · have hi' : j ≠ i' := by
      rintro rfl
      exact hi (w083281 h.symm).1
    exact (w305473 hi ω l).trans (w305473 hi' ω' l).symm
end w683382

section link
variable [Fintype A] [Fintype B] (s : ℝ) {t : v879065 B} {u : v879065 A} {χ : B → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def w591550 (k : B → A → ℚ) (χ : B → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (σ : B × A) : ∀ v, (v796793 s t u k).X v :=
  Sum.rec (χ σ.1) (ψ σ.2)

theorem w700311 (k : B → A → ℚ) (ht : w409081 t χ) (hu : w409081 u ψ) :
    w169289 (v796793 s t u k) (fun σ => k σ.1 σ.2) (w591550 s k χ ψ) := fun z => by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun β _ => sum_congr rfl fun α _ => ?_
  split_ifs with h
  · subst h
    exact (congrArg₂ (k β α * · * ·) (ht.v122109 β) (hu.v122109 α)).trans (by ring)
  · by_contra w713276
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 w713276
    refine h (funext ?_)
    rintro (v | v)
    exacts [congrFun (ht.eq (right_ne_zero_of_mul h1)) v, congrFun (hu.eq h2) v]

theorem w008458 (k : B → A → ℚ) (σ : B × A) :
    (v796793 s t u k).v764731 (w591550 s k χ ψ σ) = t.v764731 (χ σ.1) + u.v764731 (ψ σ.2) :=
  (congrArg (· + (t.w579066 + u.w579066)) (Fintype.sum_sum_type _)).trans (add_add_add_comm _ _ _ _)
end link

section pair
variable [Fintype A] (s : ℝ) {t u : v879065 A} {χ : A → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def w674897 (χ : A → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (ω : A) : ∀ v, (v908891 s t u).X v := Sum.rec (χ ω) (ψ ω)

theorem w035613 (ht : w409081 t χ) (hu : w409081 u ψ) : w169289 (v908891 s t u) (fun _ => 1) (w674897 s χ ψ) := by
  classical
  have h := (w700311 s (fun β α => if β = α then 1 else 0) ht hu).v243971 (f := fun ω : A => (ω, ω))
    (fun _ _ h => congrArg Prod.fst h) fun σ hσ => ite_eq_right fun h => hσ ⟨σ.1, Prod.ext rfl h⟩
  have hμ : ((fun σ : A × A => if σ.1 = σ.2 then (1 : ℚ) else 0) ∘ fun ω : A => (ω, ω)) = fun _ => 1 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h

theorem w760582 (ω : A) :
    (v908891 s t u).v764731 (w674897 s χ ψ ω) = t.v764731 (χ ω) + u.v764731 (ψ ω) - s * Real.log (Fintype.card A) :=
  (w240276 _ _ _).trans (congrArg (· + _) (w008458 s _ (ω, ω)))
end pair

section w482381
variable [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) {b : κ → v879065 A} {a : ι → v879065 A} (m : Matrix κ ι ℚ)
  {χ : ∀ k, A → ∀ l, (b k).X l} {ψ : ∀ i, A → ∀ l, (a i).X l}

def w951546 (χ : ∀ k, A → ∀ l, (b k).X l) (ψ : ∀ i, A → ∀ l, (a i).X l) (σ : (κ × ι) × A) :
    ∀ v, (w482381 s b a m).X v := Sum.rec (w495694 b χ (σ.1.1, σ.2)) (w495694 a ψ (σ.1.2, σ.2))

theorem w013854 (hb : ∀ k, w409081 (b k) (χ k)) (ha : ∀ i, w409081 (a i) (ψ i)) :
    w169289 (w482381 s b a m) (fun σ => m σ.1.1 σ.1.2) (w951546 s m χ ψ) := by
  classical
  have h := (w700311 s (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) (w912492 hb) (w912492 ha)).v243971
    (f := fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2)))
    (fun _ _ h => by simp only [Prod.ext_iff] at h ⊢; exact ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩)
    fun σ hσ => ite_eq_right fun h => hσ ⟨((σ.1.1, σ.2.1), σ.1.2), Prod.ext rfl (Prod.ext rfl h)⟩
  have hμ : ((fun σ : (κ × A) × ι × A => if σ.1.2 = σ.2.2 then m σ.1.1 σ.2.1 else 0) ∘
      fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2))) = fun σ => m σ.1.1 σ.1.2 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h

theorem w989193 (σ : (κ × ι) × A) : (w482381 s b a m).v764731 (w951546 s m χ ψ σ) =
    (b σ.1.1).v764731 (χ _ σ.2) + (a σ.1.2).v764731 (ψ _ σ.2) - s * Real.log (Fintype.card A) := by
  rw [← w523893 (ψ := χ), ← w523893 (ψ := ψ)]
  exact (w240276 _ _ _).trans (congrArg (· + _) (w008458 s _ ((σ.1.1, σ.2), (σ.1.2, σ.2))))

theorem w098924 {M : Type} {w501155 : A → M} {p : v297605}
    (h : ∀ i, ∃ l, (a i).d l = p ∧ ∀ ω ω', ψ i ω l = ψ i ω' l → w501155 ω = w501155 ω') :
    w925860 (w482381 s b a m) (w951546 s m χ ψ) p fun σ => (σ.1.2, w501155 σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, w833458⟩ := h σ.1.2
  obtain ⟨h1, h2⟩ := w083281 (hσ (.inr (some ⟨σ.1.2, l⟩)) hl)
  exact Prod.ext h1 (w833458 _ _ h2)

theorem w340100 {M : Type} {w501155 : A → M} {p : v297605}
    (h : ∀ k, ∃ l, (b k).d l = p ∧ ∀ ω ω', χ k ω l = χ k ω' l → w501155 ω = w501155 ω') :
    w925860 (w482381 s b a m) (w951546 s m χ ψ) (p + !₂[0, s]) fun σ => (σ.1.1, w501155 σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, w833458⟩ := h σ.1.1
  obtain ⟨h1, h2⟩ := w083281 (hσ (.inl (some ⟨σ.1.1, l⟩)) (congrArg (· + _) hl))
  exact Prod.ext h1 (w833458 _ _ h2)
end w482381

end w357961.v174784.w266426
