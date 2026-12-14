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
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset w656522} {j : ℕ} (φ : w315049 (w992292 E))

open Classical in
private def w339098 (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ) :
    w992292 E → w152394 ρ' κ' I j → w152394 ρ κ I j × κ' → ℤ
  | .inl false, a, ((.inl i, l), m) => if a = (.inl m, l) then q i m else 0
  | .inl true, (.inr r', l'), ((.inr r, l), _) => if l' = l then p r' r else 0
  | .inr _, a, ((_, l), m) => if a = (.inl m, l) then 1 else 0
  | _, _, _ => 0

omit [Fintype ρ] [Fintype κ] [Fintype κ'] in
open Classical in
private theorem w535387 {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (p : Matrix ρ' ρ ℤ)
    (q : Matrix κ κ' ℤ) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i') (m₀ : κ') (r : ρ) (i : κ)
    (ω : w731238 I j) (m : κ') (x : w992292 E → w152394 ρ' κ' I j) :
    ∏ v, w339098 p q v (x v) (w315550 s I E j r i ω v, if v ∈ v929462 E then m else m₀) =
      ∑ r', if x = w315550 s' I E j r' m ω then p r' r * q i m else 0 := by
  by_cases hqm : q i m = 0
  · rw [prod_eq_zero (mem_univ (.inl false : w992292 E))]
    · simp [hqm]
    · simp [w339098, w315550, v929462, hqm]
  have hx := hq i m hqm
  by_cases hx' : ∃ r', x = w315550 s' I E j r' m ω
  · obtain ⟨r', rfl⟩ := hx'
    rw [sum_eq_single r' ?_ (by simp), if_pos rfl, Fintype.prod_sum_type, Fintype.prod_bool]
    · simp [w339098, w315550, v929462, hx, mul_comm]
    · exact fun b _ hb => if_neg fun h => hb (w693706.w350235 h).1.symm
  rw [sum_eq_zero fun r' _ => ?_]
  swap
  · exact if_neg fun h => hx' ⟨r', h⟩
  by_contra w713276
  have w573381 := fun v => prod_ne_zero_iff.1 w713276 v (mem_univ v)
  have ho := w573381 (.inl false)
  have ht := w573381 (.inl true)
  rcases h : x (.inl true) with ⟨_ | r', l'⟩ <;> simp [w339098, w315550, v929462, h] at ho ht
  refine hx' ⟨r', funext fun v => ?_⟩
  rcases v with (_ | _) | e
  · simpa [w315550] using ho.1
  · simp [w315550, h, ht.1]
  · simpa [w339098, w315550, v929462, hx] using w573381 (.inr e)

theorem w230811 {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (w573381 : s'.v = p * s.v * q) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i)
    (hs : s.v ≠ 0) (hs' : s'.v ≠ 0) (hj : #I ≤ j) :
    w681105 φ s' I j ≤ w681105 φ s I j + φ.g (v929462 E) * Real.log (Fintype.card κ') := by
  obtain ⟨m₀, -⟩ := Function.ne_iff.1 (Function.ne_iff.1 hs').choose_spec
  letI := Classical.decEq κ'
  refine ((w972494 φ s').symm.trans_le (w448049 (N := w691570 w379041 m₀
    (w297075 s I E j)) (N' := w297075 s' I E j) (w := fun a => w219733 s I E j (.inl false) a.1) φ
    (.inl false) (w339098 p q) (fun u' u => if u'.2.1 = u.2 ∧ u'.2.2 = u.1.2.2 then
      p u'.1 u.1.1 * q u.1.2.1 u.2 else 0) ?_ ?_ (w154339 hs' hj) ?_)).trans_eq
    ((w833929 φ w379041 m₀ (w154339 hs hj) _).trans
      (congrArg (· + φ.g (v929462 E) * Real.log (Fintype.card κ')) (w972494 φ s)))
  · rintro ⟨⟨r, i, ω⟩, m⟩ x
    refine (w535387 p q (fun i i' h => (hq i i' h).1) m₀ r i ω m x).trans ?_
    show _ = ∑ u' : ρ' × κ' × w731238 I j, _
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun r' _ => ?_
    rw [sum_eq_single_of_mem m (mem_univ _), sum_eq_single_of_mem ω (mem_univ _)]
    · congr 1 <;> simp
    all_goals intro b _ hb; simp [hb]
  · rintro ⟨r', m', ω'⟩
    show (s'.v r' m' : ℚ) = ∑ u : (ρ × κ × w731238 I j) × κ', _
    simp [w691570, w297075, w573381, Matrix.mul_apply, Fintype.sum_prod_type, sum_mul, ite_and]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rintro ⟨r', m', ω'⟩ ⟨⟨r, i, ω⟩, m⟩ hk
    simp only [ne_eq, ite_eq_right_iff, not_imp] at hk
    obtain ⟨⟨rfl, rfl⟩, hk⟩ := hk
    obtain ⟨hx, hb⟩ := hq i _ (right_ne_zero_of_mul hk)
    simpa [w297075, w691570, w219733, w315550, hx] using hb

private theorem w833274 {A B : Type} [Fintype A] [DecidableEq B] (e : A ≃ A) {f g : A → B}
    (h : ∀ a b, f (e a) = f (e b) ↔ g a = g b) : #(univ.image f) = #(univ.image g) := by
  have key (k : A → B) : #(univ.image k) = Nat.card (Quotient (Setoid.ker k)) := by
    rw [Nat.card_congr (Setoid.quotientKerEquivRange k), Nat.card_eq_card_toFinset,
      Set.toFinset_range]
  have hk : Setoid.ker (f ∘ e) = Setoid.ker g := Setoid.ext h
  have h1 : #(univ.image f) = #(univ.image (f ∘ e)) := by
    classical
    rw [← image_image, image_univ_equiv]
  rw [h1, key, key, hk]

theorem w710515 {g : Equiv.Perm (v257026 w656522)} (hg : Renaming g I) (x : w142571 w656522) :
    w514920 (x.move g) I j = w514920 x I j := by
  obtain ⟨e, he⟩ := w017704 hg j
  have key (Y : v973332 w656522) : w856124 (Y.move g) I j = w856124 Y I j := by
    unfold w856124
    rw [w833274 e (he Y)]
  simp only [w514920, w142571.move, key]

theorem w457753 (s : w911996 w656522 ρ κ) (s' : w911996 w656522 ρ' κ') {g : Equiv.Perm (v257026 w656522)}
    (hg : Renaming g I) (hs : s.v ≠ 0 ∨ s'.v ≠ 0) (hj : #I ≤ j) :
    w681105 φ ((s.w809305 (w142571.move g)).v078602 s') I j = w681105 φ (s.v078602 s') I j := by
  have := w731238.v221347 hj
  have h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (w297075 s' I E j).c u ≠ 0 := hs.imp (fun h => by
    obtain ⟨r, hr⟩ := Function.ne_iff.1 h
    exact ⟨r, Function.ne_iff.1 hr⟩) fun h => w154339 h hj
  obtain ⟨e, he⟩ := w017704 hg j
  unfold w681105
  rw [w822257 φ (s.w809305 (w142571.move g)) s' hj h, w822257 φ s s' hj h]
  simp only [w911996.w809305, w710515 hg]
  refine (v479324.w737682 _ e (fun q a b => ?_) _).symm
  rcases q with _ | ⟨i, e'⟩
  · exact e.injective.eq_iff
  · exact he (s.x i e') a b

section w680292
variable [DecidableEq κ] (s : w911996 w656522 ρ κ) (i : κ) (a : ℤ) (c : ℝ)

open Classical in
private theorem w805692 (z : w992292 E → w152394 ρ κ I j) :
    w158275 (s.w680292 i a c) I E j z =
      (if (z (.inl false)).1 = .inl i then (a : ℚ) else 1) * w158275 s I E j z := by
  simp only [w158275, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i' _ => sum_congr rfl fun ω _ => ?_
  rw [show w315550 (s.w680292 i a c) I E j r i' ω = w315550 s I E j r i' ω from rfl]
  by_cases hz : z = w315550 s I E j r i' ω
  · subst hz
    by_cases hi : i' = i <;> simp [w911996.w680292, w315550, hi]
  · simp [hz]

private theorem w251228 (n : ℕ) (τ : w992292 E → κ ⊕ ρ → ℕ) :
    w136502 (s.w680292 i a c) I E j n τ = (a : ℚ) ^ w297801 τ i • w136502 s I E j n τ := by
  funext z
  simp only [w136502, v804236, Pi.smul_apply, smul_eq_mul]
  split_ifs with hτ
  · simp only [w857491, w805692, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one]
    congr 2
    convert hτ (.inl false) (.inl i)
  · simp

private theorem w787912 (τ : w992292 E → κ ⊕ ρ → ℕ) :
    w287727 (Λ := fun _ => κ ⊕ ρ) (w240809 (s.w680292 i a c) I E j) τ =
      w287727 (Λ := fun _ => κ ⊕ ρ) (w240809 s I E j) τ + c * w297801 τ i := by
  have key (i' : κ) : ((if i' = i then s.β i' + c else s.β i') - w514920 (s.x i') I j) *
      (τ (.inl false) (.inl i') : ℝ) = (s.β i' - w514920 (s.x i') I j) * τ (.inl false) (.inl i') +
      if i' = i then c * τ (.inl false) (.inl i') else 0 := by
    split_ifs <;> ring
  simp [w287727, w240809, Fintype.sum_sum_type, w911996.w680292, key, sum_add_distrib, w297801]

theorem w463724 (ha : a ≠ 0)
    (h : ∀ {X : w992292 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      φ.val ((a : ℚ) • T) = φ.val T - 1) (hs : s.v ≠ 0) (hs' : (s.w680292 i a 1).v ≠ 0)
    (hj : #I ≤ j) :
    w681105 φ (s.w680292 i a 1) I j = w681105 φ s I j := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have w713276 (n : ℕ) (τ : w992292 E → κ ⊕ ρ → ℕ) :
      w136502 (s.w680292 i a 1) I E j n τ ≠ 0 ↔ w136502 s I E j n τ ≠ 0 := by
    rw [w251228]
    exact smul_ne_zero_iff_right (pow_ne_zero _ ha')
  have key (n : ℕ) (τ : w992292 E → κ ⊕ ρ → ℕ) (hp : w136502 s I E j n τ ≠ 0) :
      φ.val (w136502 (s.w680292 i a 1) I E j n τ) +
        w287727 (Λ := fun _ => κ ⊕ ρ) (w240809 (s.w680292 i a 1) I E j) τ =
      φ.val (w136502 s I E j n τ) + w287727 (Λ := fun _ => κ ⊕ ρ) (w240809 s I E j) τ := by
    rw [w251228, w427714 φ ha' h hp, w787912]
    ring
  rw [w681105, w681105, w617761, w617761]
  exact le_antisymm
    (w784391 φ _ _ _ _ (w353219 hs' hj) fun n τ hp =>
      ⟨(w713276 n τ).1 hp, (key n τ ((w713276 n τ).1 hp)).le⟩)
    (w784391 φ _ _ _ _ (w353219 hs hj) fun n τ hp =>
      ⟨(w713276 n τ).2 hp, (key n τ hp).ge⟩)

end w680292
end w357961.v174784.w621117
