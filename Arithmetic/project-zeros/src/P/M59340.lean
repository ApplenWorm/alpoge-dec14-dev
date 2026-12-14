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

theorem w902857 {e : v879065 A} {ψ : A → ∀ l, e.X l} (h1 : ∀ ω, e.T ω (ψ ω) = 1)
    (h0 : ∀ ω z, e.T ω z ≠ 0 → z = ψ ω) : w409081 e ψ := by
  intro ω z
  split_ifs with hz
  · exact hz ▸ h1 ω
  · exact not_not.1 fun h => hz (h0 ω z h)

theorem w409081.v122109 {e : v879065 A} {ψ : A → ∀ l, e.X l} (h : w409081 e ψ) (ω : A) : e.T ω (ψ ω) = 1 := by
  rw [h, ite_eq_left rfl]

theorem w409081.eq {e : v879065 A} {ψ : A → ∀ l, e.X l} (h : w409081 e ψ) {ω : A} {z} (hz : e.T ω z ≠ 0) :
    z = ψ ω :=
  not_not.1 fun w713276 => hz (by rw [h, ite_eq_right w713276])

section tell
variable {e : v879065 A} {ψ : A → ∀ l, e.X l} {Q : Type} [Fintype Q] (M : Q → Type)
  [∀ p, Fintype (M p)] (w501155 : ∀ p, A → M p) (q : Q → v297605)

def w716667 (ψ : A → ∀ l, e.X l) (ω : A) : ∀ l, (e.v760593 M w501155 q).X l :=
  Sum.rec (ψ ω) fun p => w501155 p ω

theorem w409081.v760593 (h : w409081 e ψ) : w409081 (e.v760593 M w501155 q) (w716667 M w501155 q ψ) := by
  refine w902857 (fun ω => (ite_eq_left fun _ => rfl).trans (h.v122109 ω)) fun ω z hz => ?_
  by_cases hp : ∀ p, z (.inr p) = w501155 p ω
  · have e1 := h.eq ((ite_eq_left hp).symm.trans_ne hz)
    funext v
    cases v with
    | inl l => exact congrFun e1 l
    | inr p => exact hp p
  · exact absurd (ite_eq_right hp) hz

theorem w921478 (ω : A) : (e.v760593 M w501155 q).v764731 (w716667 M w501155 q ψ ω) = e.v764731 (ψ ω) := by
  simp only [v879065.v764731]
  erw [Fintype.sum_sum_type]
  simp [v879065.v760593, w716667]
end tell

section w683382
variable [Fintype ι] {a : ι → v879065 A} {ψ : ∀ i, A → ∀ l, (a i).X l}

open Classical in
def w495694 (a : ι → v879065 A) (ψ : ∀ i, A → ∀ l, (a i).X l) (s : ι × A) : ∀ l, (v879065.w683382 a).X l :=
  Option.rec s.1 fun p => if p.1 = s.1 then some (ψ p.1 s.2 p.2) else none

theorem w786085 (i : ι) (ω : A) (l : (a i).L) :
    w495694 a ψ (i, ω) (some ⟨i, l⟩) = some (ψ i ω l) :=
  ite_eq_left rfl

theorem w305473 {i j : ι} (h : j ≠ i) (ω : A) (l : (a j).L) :
    w495694 a ψ (i, ω) (some ⟨j, l⟩) = none :=
  ite_eq_right h

theorem w912492 (h : ∀ i, w409081 (a i) (ψ i)) : w409081 (v879065.w683382 a) (w495694 a ψ) := by
  refine w902857 (fun ⟨i, ω⟩ => ?_) fun ⟨i, ω⟩ z hz => ?_
  · refine (ite_eq_left rfl).trans <| (ite_eq_left fun j l hj => w305473 hj ω l).trans <|
      (sum_eq_single (ψ i ω) ?_ (by simp)).trans <|
      (ite_eq_left fun l => w786085 i ω l).trans ((h i).v122109 ω)
    refine fun x _ hx => ite_eq_right fun hl => hx (funext fun l => ?_)
    exact (Option.some.inj ((w786085 i ω l).symm.trans (hl l))).symm
  · simp only [v879065.w683382, w930260.w088085] at hz
    split_ifs at hz with h1 h2
    · obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hz
      have h3 : ∀ l, z (some ⟨i, l⟩) = some (x l) := not_not.1 fun h3 => hx (ite_eq_right h3)
      obtain rfl := (h i).eq ((ite_eq_left h3).symm.trans_ne hx)
      funext o
      rcases o with _ | ⟨j, l⟩
      · exact h1
      · by_cases hj : j = i
        · subst hj
          rw [h3 l, w786085]
        · rw [h2 j l hj, w305473 hj]
    all_goals exact absurd rfl hz

theorem w523893 (i : ι) (ω : A) : (v879065.w683382 a).v764731 (w495694 a ψ (i, ω)) = (a i).v764731 (ψ i ω) := by
  simp only [v879065.v764731]
  erw [Fintype.sum_option, Fintype.sum_sigma, sum_eq_single i]
  · simp [v879065.w683382, w495694, add_comm]
  · exact fun j _ hj => sum_eq_zero fun y _ =>
      congrArg (fun o => Option.elim o 0 ((a j).wt y)) (w305473 hj ω y)
  · exact fun h => absurd (mem_univ i) h

theorem w083281 {i : ι} {ω : A} {s' : ι × A} {l : (a i).L}
    (h : w495694 a ψ (i, ω) (some ⟨i, l⟩) = w495694 a ψ s' (some ⟨i, l⟩)) :
    i = s'.1 ∧ ψ i ω l = ψ i s'.2 l := by
  obtain ⟨j, ω'⟩ := s'
  rw [w786085] at h
  by_cases hi : i = j
  · subst hi
    rw [w786085] at h
    exact ⟨rfl, Option.some.inj h⟩
  · rw [w305473 hi] at h
    cases h

theorem w815198 {a' : ι → v879065 A} {ψ' : ∀ i, A → ∀ l, (a' i).X l} {j : ι} {l : (a j).L}
    {l' : (a' j).L} (hl : ∀ ω ω', ψ' j ω l' = ψ' j ω' l' → ψ j ω l = ψ j ω' l) {s s' : ι × A}
    (h : w495694 a' ψ' s (some ⟨j, l'⟩) = w495694 a' ψ' s' (some ⟨j, l'⟩)) :
    w495694 a ψ s (some ⟨j, l⟩) = w495694 a ψ s' (some ⟨j, l⟩) := by
  obtain ⟨i, ω⟩ := s
  obtain ⟨i', ω'⟩ := s'
  by_cases hi : j = i
  · subst hi
    obtain ⟨h1, h2⟩ := w083281 h
    dsimp only at h1 h2
    subst h1
    rw [w786085, w786085, hl _ _ h2]
  · have hi' : j ≠ i' := by
      rintro rfl
      rw [w305473 hi, w786085] at h
      cases h
    rw [w305473 hi, w305473 hi']
end w683382

section link
variable [Fintype A] [Fintype B] (s : ℝ) {t : v879065 B} {u : v879065 A} {χ : B → ∀ l, t.X l}
  {ψ : A → ∀ l, u.X l}

def w591550 (k : B → A → ℚ) (χ : B → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (σ : B × A) :
    ∀ v, (v796793 s t u k).X v :=
  Sum.rec (χ σ.1) (ψ σ.2)

theorem w700311 (k : B → A → ℚ) (ht : w409081 t χ) (hu : w409081 u ψ) :
    w169289 (v796793 s t u k) (fun σ => k σ.1 σ.2) (w591550 s k χ ψ) := by
  intro z
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun β _ => sum_congr rfl fun α _ => ?_
  have e : z = w591550 s k χ ψ (β, α) ↔
      (fun l => z (.inl l) : ∀ l, t.X l) = χ β ∧ (fun l => z (.inr l) : ∀ l, u.X l) = ψ α := by
    refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => funext fun v => ?_⟩
    cases v with
    | inl l => exact congrFun h1 l
    | inr l => exact congrFun h2 l
  refine (congrArg₂ (fun x y => k β α * x * y) (ht β _) (hu α _)).trans ?_
  by_cases h1 : (fun l => z (.inl l) : ∀ l, t.X l) = χ β
  · by_cases h2 : (fun l => z (.inr l) : ∀ l, u.X l) = ψ α
    · rw [ite_eq_left (e.2 ⟨h1, h2⟩)]
      exact (congrArg₂ (fun x y => k β α * x * y) (ite_eq_left h1) (ite_eq_left h2)).trans (by simp)
    · rw [ite_eq_right fun h => h2 (e.1 h).2]
      exact (congrArg (k β α * _ * ·) (ite_eq_right h2)).trans (mul_zero _)
  · rw [ite_eq_right fun h => h1 (e.1 h).1]
    exact (congrArg (fun x => k β α * x * _) (ite_eq_right h1)).trans (by simp)

theorem w008458 (k : B → A → ℚ) (σ : B × A) :
    (v796793 s t u k).v764731 (w591550 s k χ ψ σ) = t.v764731 (χ σ.1) + u.v764731 (ψ σ.2) := by
  simp only [w930260.v764731, v879065.v764731]
  erw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _
end link

section pair
variable [Fintype A] (s : ℝ) {t u : v879065 A} {χ : A → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def w674897 (χ : A → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (ω : A) : ∀ v, (v908891 s t u).X v :=
  Sum.rec (χ ω) (ψ ω)

open Classical in
theorem w035613 (ht : w409081 t χ) (hu : w409081 u ψ) :
    w169289 (v908891 s t u) (fun _ => 1) (w674897 s χ ψ) := by
  refine w169289.up ?_ _
  have h := (w700311 s (fun β α => if β = α then 1 else 0) ht hu).v243971
    (f := fun ω : A => (ω, ω)) (fun _ _ e => congrArg Prod.fst e)
    fun σ hσ => ite_eq_right fun e => hσ ⟨σ.1, Prod.ext rfl e⟩
  have e : (fun σ : A × A => if σ.1 = σ.2 then (1 : ℚ) else 0) ∘ (fun ω => (ω, ω)) = fun _ => 1 :=
    funext fun _ => ite_eq_left rfl
  exact e ▸ h

theorem w760582 (ω : A) :
    (v908891 s t u).v764731 (w674897 s χ ψ ω) =
      t.v764731 (χ ω) + u.v764731 (ψ ω) - s * Real.log (Fintype.card A) := by
  refine (w240276 _ _ _).trans ?_
  rw [sub_eq_add_neg]
  exact congrArg (· + _) (w008458 s _ (ω, ω))
end pair

section w482381
variable [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) {b : κ → v879065 A} {a : ι → v879065 A}
  (m : Matrix κ ι ℚ) {χ : ∀ k, A → ∀ l, (b k).X l} {ψ : ∀ i, A → ∀ l, (a i).X l}

def w951546 (χ : ∀ k, A → ∀ l, (b k).X l) (ψ : ∀ i, A → ∀ l, (a i).X l) (σ : (κ × ι) × A) :
    ∀ v, (w482381 s b a m).X v := Sum.rec (w495694 b χ (σ.1.1, σ.2)) (w495694 a ψ (σ.1.2, σ.2))

open Classical in
theorem w013854 (hb : ∀ k, w409081 (b k) (χ k)) (ha : ∀ i, w409081 (a i) (ψ i)) :
    w169289 (w482381 s b a m) (fun σ => m σ.1.1 σ.1.2) (w951546 s m χ ψ) := by
  refine w169289.up ?_ _
  have h := (w700311 s (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) (w912492 hb)
    (w912492 ha)).v243971 (f := fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2)))
    (fun _ _ e => Prod.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e))
      (congrArg (·.1.2) e))
    fun σ hσ => ite_eq_right fun e => hσ ⟨((σ.1.1, σ.2.1), σ.1.2), Prod.ext rfl (Prod.ext rfl e)⟩
  have e : (fun σ : (κ × A) × ι × A => if σ.1.2 = σ.2.2 then m σ.1.1 σ.2.1 else 0) ∘
      (fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2))) = fun σ => m σ.1.1 σ.1.2 :=
    funext fun _ => ite_eq_left rfl
  exact e ▸ h

theorem w989193 (σ : (κ × ι) × A) : (w482381 s b a m).v764731 (w951546 s m χ ψ σ) =
    (b σ.1.1).v764731 (χ _ σ.2) + (a σ.1.2).v764731 (ψ _ σ.2) - s * Real.log (Fintype.card A) := by
  refine (w240276 _ _ _).trans ?_
  rw [sub_eq_add_neg]
  refine congrArg (· + _) ((w008458 s _ ((σ.1.1, σ.2), (σ.1.2, σ.2))).trans ?_)
  rw [w523893, w523893]

theorem w098924 {M : Type} {w501155 : A → M} {p : v297605}
    (h : ∀ i, ∃ l, (a i).d l = p ∧ ∀ ω ω', ψ i ω l = ψ i ω' l → w501155 ω = w501155 ω') :
    w925860 (w482381 s b a m) (w951546 s m χ ψ) p fun σ => (σ.1.2, w501155 σ.2) := by
  intro σ σ' H
  obtain ⟨l, hp, hl⟩ := h σ.1.2
  obtain ⟨e1, e2⟩ := w083281 (a := a) (ψ := ψ) (ω := σ.2) (s' := (σ'.1.2, σ'.2)) (l := l)
    (H (.inr (some ⟨σ.1.2, l⟩)) hp)
  exact Prod.ext e1 (hl _ _ e2)

theorem w340100 {M : Type} {w501155 : A → M} {p : v297605}
    (h : ∀ k, ∃ l, (b k).d l = p ∧ ∀ ω ω', χ k ω l = χ k ω' l → w501155 ω = w501155 ω') :
    w925860 (w482381 s b a m) (w951546 s m χ ψ) (p + !₂[0, s]) fun σ => (σ.1.1, w501155 σ.2) := by
  intro σ σ' H
  obtain ⟨l, hp, hl⟩ := h σ.1.1
  obtain ⟨e1, e2⟩ := w083281 (a := b) (ψ := χ) (ω := σ.2) (s' := (σ'.1.1, σ'.2)) (l := l)
    (H (.inl (some ⟨σ.1.1, l⟩)) (congrArg (· + !₂[0, s]) hp))
  exact Prod.ext e1 (hl _ _ e2)
end w482381

end w357961.v174784.w266426
