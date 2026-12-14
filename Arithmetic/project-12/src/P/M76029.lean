module

public import P.M73540
public import P.M75012
import P.M96105
import P.M13762

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w621117
open w114273
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset w656522} {j : ℕ}
  (φ : w315049 (w992292 E))

open Classical in
private def w339098 (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ) :
    w992292 E → w152394 ρ' κ' I j → w152394 ρ κ I j × κ' → ℤ
  | .inl false, a, ((.inl i, l), m) => if a = (.inl m, l) then q i m else 0
  | .inl true, (.inr r', l'), ((.inr r, l), _) => if l' = l then p r' r else 0
  | .inr _, a, ((_, l), m) => if a = (.inl m, l) then 1 else 0
  | _, _, _ => 0

omit [Fintype ρ] [Fintype κ] [Fintype κ'] in
open Classical in
private theorem w535387 {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i') (m₀ : κ') (r : ρ) (i : κ) (ω : w731238 I j) (m : κ')
    (x : w992292 E → w152394 ρ' κ' I j) :
    ∏ v, w339098 p q v (x v) (w315550 s I E j r i ω v, if v ∈ v929462 E then m else m₀) =
      ∑ r', if x = w315550 s' I E j r' m ω then p r' r * q i m else 0 := by
  have ho : w339098 p q (E := E) (.inl false) (x (.inl false)) ((.inl i, ω.w501155 ⊥), m) =
      if x (.inl false) = (.inl m, ω.w501155 ⊥) then q i m else 0 := rfl
  rcases eq_or_ne (q i m) 0 with h0 | h0
  · rw [prod_eq_zero (mem_univ (.inl false)) (by simp [w315550, v929462, ho, h0])]
    simp [h0]
  by_cases hx : ∃ r', x = w315550 s' I E j r' m ω
  · obtain ⟨r', rfl⟩ := hx
    refine Eq.trans ?_ (sum_eq_single r' (fun _ _ h => ite_eq_right fun e => h (w693706.w350235 e).1.symm)
      (by simp)).symm
    simp [Fintype.prod_sum_type, w315550, v929462, w339098, hq i m h0]
  · refine Eq.trans ?_ (sum_eq_zero fun r' _ => ite_eq_right fun e => hx ⟨r', e⟩).symm
    by_contra w713276
    have h := fun v => prod_ne_zero_iff.1 w713276 v (mem_univ v)
    obtain ⟨r', hr'⟩ : ∃ r', x (.inl true) = (.inr r', ω.w501155 ⊥) := by
      have ht := h (.inl true)
      rcases hx' : x (.inl true) with ⟨a | r', l⟩ <;> simp [hx', w315550, w339098] at ht
      exact ⟨r', by rw [ht.1]⟩
    refine hx ⟨r', funext ?_⟩
    rintro ((_ | _) | a)
    · exact (by simpa [w315550, v929462, ho] using h (.inl false) : _ ∧ _).1
    · exact hr'
    · simpa [w315550, v929462, w339098, hq i m h0] using h (.inr a)

theorem w230811 {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (w573381 : s'.v = p * s.v * q) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) (hs : s.v ≠ 0)
    (hs' : s'.v ≠ 0) (hj : #I ≤ j) :
    w681105 φ s' I j ≤ w681105 φ s I j + φ.g (v929462 E) * Real.log (Fintype.card κ') := by
  classical
  obtain ⟨⟨-, m₀, -⟩, -⟩ := w154339 (E := E) hs' hj
  rw [← w810985 φ w379041 m₀ hs hj, w681105, ← w972494]
  refine w448049 (N := w691570 w379041 m₀ (w297075 s I E j)) (N' := w297075 s' I E j) φ _ (w339098 p q)
    (fun u' u => if u'.2 = (u.2, u.1.2.2) then p u'.1 u.1.1 * q u.1.2.1 u.2 else 0)
    ?_ ?_ (w154339 hs' hj) ?_
  · rintro ⟨⟨r, i, ω⟩, m⟩ x
    refine (w535387 p q (fun i i' h => (hq i i' h).1) m₀ r i ω m x).trans ?_
    refine Eq.trans (sum_congr rfl fun r' _ => ?_) (Fintype.sum_prod_type _).symm
    rw [sum_eq_single (m, ω) (fun _ _ h => by simp [h]) (by simp)]
    simp [w297075]
  · rintro ⟨r', m, ω⟩
    have h : s'.v r' m = ∑ r, ∑ i, p r' r * q i m * s.v r i := by
      simp only [w573381, Matrix.mul_apply, sum_mul, mul_right_comm _ (s.v _ _)]
      exact sum_comm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    simp [w297075, w691570, Fintype.sum_prod_type, h, ite_and]
  · rintro ⟨r', m', ω'⟩ ⟨⟨r, i, ω⟩, m⟩ h
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    obtain ⟨h3, h4⟩ := hq _ _ (right_ne_zero_of_mul h2)
    exact sub_le_sub h4 (congrArg (w514920 · I j) h3).le

private theorem w833274 {A B : Type} [Fintype A] [DecidableEq B] (e : A ≃ A) {f g : A → B}
    (h : ∀ a b, f (e a) = f (e b) ↔ g a = g b) : #(univ.image f) = #(univ.image g) := by
  refine card_bij (fun b hb => g (e.symm (mem_image.1 hb).choose)) (fun _ _ => mem_image_of_mem _ (mem_univ _))
    (fun b hb b' hb' hg => ?_) fun c hc => ?_
  · rw [← (mem_image.1 hb).choose_spec.2, ← (mem_image.1 hb').choose_spec.2]
    simpa using (h _ _).2 hg
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hc
    have hm : f (e a) ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
    exact ⟨_, hm, (h _ _).1 (by rw [e.apply_symm_apply, (mem_image.1 hm).choose_spec.2])⟩

theorem w710515 {g : Equiv.Perm (v257026 w656522)} (hg : Renaming g I) (x : w142571 w656522) :
    w514920 (x.move g) I j = w514920 x I j := by
  obtain ⟨e, he⟩ := w017704 hg j
  simp only [w514920, w856124, w142571.move, w833274 e (he _)]

theorem w457753 (s : w911996 w656522 ρ κ) (s' : w911996 w656522 ρ' κ') {g : Equiv.Perm (v257026 w656522)} (hg : Renaming g I)
    (hs : s.v ≠ 0 ∨ s'.v ≠ 0) (hj : #I ≤ j) :
    w681105 φ ((s.w809305 (w142571.move g)).v078602 s') I j = w681105 φ (s.v078602 s') I j := by
  have := w731238.v221347 hj
  obtain ⟨e, he⟩ := w017704 hg j
  have w713276 : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (w297075 s' I E j).c u ≠ 0 :=
    hs.imp (fun h => (Function.ne_iff.1 h).imp fun _ => Function.ne_iff.1) fun h => w154339 h hj
  rw [w681105, w681105, w822257 φ s s' hj w713276, w822257 φ (s.w809305 _) s' hj w713276]
  simp only [w911996.w809305, w710515 hg]
  refine (v479324.w737682 _ e ?_ _).symm
  rintro (_ | q) a b
  · exact e.injective.eq_iff
  · exact he ..

section w680292
variable [DecidableEq κ] (s : w911996 w656522 ρ κ) (i : κ) (a : ℤ) (c : ℝ)

open Classical in
private theorem w805692 (z : w992292 E → w152394 ρ κ I j) :
    w158275 (s.w680292 i a c) I E j z = (if (z (.inl false)).1 = .inl i then (a : ℚ) else 1) * w158275 s I E j z := by
  simp only [w158275, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i' _ => sum_congr rfl fun ω _ => ?_
  by_cases h : z = w315550 s I E j r i' ω
  · rw [ite_eq_left (by exact h), ite_eq_left h, h]
    by_cases hi : i' = i <;> simp [w911996.w680292, w315550, hi]
  · rw [ite_eq_right (by exact h), ite_eq_right h, mul_zero]

private theorem w251228 (n : ℕ) (τ : w992292 E → κ ⊕ ρ → ℕ) :
    w136502 (s.w680292 i a c) I E j n τ = (a : ℚ) ^ w297801 τ i • w136502 s I E j n τ := by
  funext z
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hz : ∀ v, w361913 (fun a : w152394 ρ κ I j => a.1) (z v) = τ v
  · rw [w136502, w136502, w073928 _ _ hz, w073928 _ _ hz, w297801, ← hz]
    simp only [w857491, w805692, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one, w361913]
    congr
  · rw [w136502, w136502, w202643 _ _ hz, w202643 _ _ hz, mul_zero]

private theorem w787912 (τ : w992292 E → κ ⊕ ρ → ℕ) :
    w287727 (Λ := fun _ => κ ⊕ ρ) (w240809 (s.w680292 i a c) I E j) τ =
      w287727 (Λ := fun _ => κ ⊕ ρ) (w240809 s I E j) τ + c * w297801 τ i := by
  have h (i' : κ) : (s.w680292 i a c).β i' = s.β i' + if i' = i then c else 0 := by
    by_cases hi : i' = i <;> simp [w911996.w680292, hi]
  have hx : (s.w680292 i a c).x = s.x := rfl
  simp [w287727, Fintype.sum_sum_type, w240809, h, hx, add_sub_right_comm, add_mul, sum_add_distrib]

theorem w463724 (ha : a ≠ 0)
    (h : ∀ {X : w992292 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      φ.val ((a : ℚ) • T) = φ.val T - 1) (hs : s.v ≠ 0) (hs' : (s.w680292 i a 1).v ≠ 0) (hj : #I ≤ j) :
    w681105 φ (s.w680292 i a 1) I j = w681105 φ s I j := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have w713276 (n τ) : w136502 (s.w680292 i a 1) I E j n τ ≠ 0 ↔ w136502 s I E j n τ ≠ 0 := by
    rw [w251228, smul_ne_zero_iff, and_iff_right (pow_ne_zero _ ha')]
  have w107972 (n τ) (hτ : w136502 s I E j n τ ≠ 0) :
      φ.val (w136502 (s.w680292 i a 1) I E j n τ) + w287727 (Λ := fun _ => κ ⊕ ρ) (w240809 (s.w680292 i a 1) I E j) τ =
        φ.val (w136502 s I E j n τ) + w287727 (Λ := fun _ => κ ⊕ ρ) (w240809 s I E j) τ := by
    rw [w251228, w787912, w427714 φ ha' h hτ]
    ring
  rw [w681105, w681105, w617761, w617761]
  exact le_antisymm
    (w784391 φ _ _ _ _ (w353219 hs' hj) fun n τ hτ =>
      ⟨(w713276 n τ).1 hτ, (w107972 n τ ((w713276 n τ).1 hτ)).le⟩)
    (w784391 φ _ _ _ _ (w353219 hs hj) fun n τ hτ => ⟨(w713276 n τ).2 hτ, (w107972 n τ hτ).ge⟩)

end w680292
end w357961.v174784.w621117
