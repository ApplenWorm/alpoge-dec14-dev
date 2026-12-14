module
public import P.M22134
public import P.M93054

@[expose] public section

namespace w357961.v810778.w617791
open Finset w933934 Classical
open W (F)
open Comp (w843220)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x x' w s : ℕ} {p : w049791} {ι : Type}

def w719550 (y : Bool × Bool × w433119 x' w → F) : Fin 4 → w433119 x' w → F :=
  ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => y (true, true, q), fun q => y (false, true, q)]

def w402175 (S : w599178 D i p x' w s) (c : Fin (x' + 1)) (b : Bool) (z : Option (Bool × Fin c) × Fin w → F)
    (y : Bool × w433119 x' w → F) : w654877 :=
  ∑ t, S.P c (cond b 1 0) (fun k => z (none, k)) (fun q => y (false, q)) (fun q => z (some (false, q.1), q.2)) t *
    S.P c (cond b 2 3) (fun k => z (none, k)) (fun q => y (true, q)) (fun q => z (some (true, q.1), q.2)) t

def w353890 (S : w599178 D i p x' w s) (h b : Bool) (z : (Bool × Fin x') × Fin w → F) (y : Bool × w433119 x' w → F) : w654877 :=
  cond b (v777704 (z = fun q => y (q.1.1, q.1.2, q.2))) (S.G h ![fun q => y (false, q), fun q => z ((false, q.1), q.2),
    fun q => z ((true, q.1), q.2), fun q => y (true, q)])

variable (S : w599178 D i p x' w s)

lemma w291299 [Nonempty ι] (hs : w ≤ s) (c : Fin (x' + 1)) (b : Bool)
    {z : (ι → F) → Option (Bool × Fin c) × Fin w → F} {y : (ι → F) → Bool × w433119 x' w → F} (hz : ∀ k, w843220 (z · k))
    (hy : ∀ k, w843220 (y · k)) : w892023 D i ((2 * x' + 3) * s) fun u => w402175 S c b (z u) (y u) := by
  have hΦ : w892023 D i (s + s) fun x : ι ⊕ w433119 (x' + 1 - c) w → F =>
      S.P c (cond b 1 0) (fun k => z (fun j => x (.inl j)) (none, k)) (fun q => y (fun j => x (.inl j)) (false, q))
        (fun q => z (fun j => x (.inl j)) (some (false, q.1), q.2)) (fun q => x (.inr q)) *
      S.P c (cond b 2 3) (fun k => z (fun j => x (.inl j)) (none, k)) (fun q => y (fun j => x (.inl j)) (true, q))
        (fun q => z (fun j => x (.inl j)) (some (true, q.1), q.2)) (fun q => x (.inr q)) :=
    (S.w209694 c _ (fun k => (hz (none, k)).w876644 Sum.inl) (fun k => (hy (false, k)).w876644 Sum.inl)
      (fun k => (hz (some (false, k.1), k.2)).w876644 Sum.inl) fun k => w843220.v910903 (Sum.inr k)).mul
      (S.w209694 c _ (fun k => (hz (none, k)).w876644 Sum.inl) (fun k => (hy (true, k)).w876644 Sum.inl)
        (fun k => (hz (some (true, k.1), k.2)).w876644 Sum.inl) fun k => w843220.v910903 (Sum.inr k))
  refine hΦ.v078602.mono ?_ fun u => rfl
  simp only [w433119, Fintype.card_prod, Fintype.card_fin]
  have : (x' + 1 - c) * w ≤ (x' + 1) * s := Nat.mul_le_mul (Nat.sub_le _ _) hs
  nlinarith

lemma w353179 (hs : w ≤ s) (h b : Bool) {z : (ι → F) → (Bool × Fin x') × Fin w → F}
    {y : (ι → F) → Bool × w433119 x' w → F} (hz : ∀ k, w843220 (z · k)) (hy : ∀ k, w843220 (y · k)) :
    w892023 D i ((2 * x' + 3) * s) fun u => w353890 S h b (z u) (y u) := by
  cases b
  · refine (S.w122306 h (X := fun u => ![fun q => y u (false, q), fun q => z u ((false, q.1), q.2),
        fun q => z u ((true, q.1), q.2), fun q => y u (true, q)]) fun v k => ?_).mono (by nlinarith) fun u => rfl
    fin_cases v
    · exact hy (false, k)
    · exact hz ((false, k.1), k.2)
    · exact hz ((true, k.1), k.2)
    · exact hy (true, k)
  · refine (w892023.v017853 (w174327 hz fun k => hy (k.1.1, k.1.2, k.2))).mono ?_ fun u => rfl
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have := Nat.mul_le_mul_left (2 * x') hs
    nlinarith

lemma w685148 {A B : Type} [Fintype A] [Fintype B] (H : (B → F) → (A × B → F) → (A × B → F) → w654877) :
    ∑ z : Option (Bool × A) × B → F, H (fun k => z (none, k)) (fun q => z (some (false, q.1), q.2))
      (fun q => z (some (true, q.1), q.2)) = ∑ θ, ∑ f₀, ∑ f₁, H θ f₀ f₁ := by
  let e : (Option (Bool × A) × B → F) ≃ (B → F) × (A × B → F) × (A × B → F) :=
    { toFun := fun z => (fun k => z (none, k), fun q => z (some (false, q.1), q.2), fun q => z (some (true, q.1), q.2))
      invFun := fun t q => match q with
        | (none, k) => t.1 k
        | (some (false, a), k) => t.2.1 (a, k)
        | (some (true, a), k) => t.2.2 (a, k)
      left_inv := fun z => by funext q; rcases q with ⟨_ | ⟨_ | _, a⟩, k⟩ <;> rfl
      right_inv := fun t => rfl }
  refine (Fintype.sum_equiv e _ (fun t => H t.1 t.2.1 t.2.2) fun z => rfl).trans ?_
  simp only [Fintype.sum_prod_type]

lemma w966566 (c : Fin (x' + 1)) (y : Bool × Bool × w433119 x' w → F) :
    ∑ z, ∏ b, w402175 S c b z (fun q => y (b, q)) = hat S.P c (w719550 y) := by
  refine (w685148 (fun θ f₀ f₁ => ∏ b, ∑ t, S.P c (cond b 1 0) θ (fun q => y (b, false, q)) f₀ t *
    S.P c (cond b 2 3) θ (fun q => y (b, true, q)) f₁ t)).trans ?_
  simp only [hat, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun f₁ _ => ?_
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
  dsimp [w719550]
  ring

lemma w740867 (h : Bool) (y : Bool × Bool × w433119 x' w → F) :
    ∑ z, ∏ b, w353890 S h b z (fun q => y (b, q)) = S.G h (w719550 y) := by
  simp only [w353890, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
  rw [w357961.v810778.w967944]
  rfl

lemma w171038 {A B : Type} [Fintype A] [Fintype B] (H : A → A → B → B → w654877) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  have := Finset.sum_comm (s := (univ : Finset (A × A))) (t := (univ : Finset (B × B)))
    (f := fun p q => H p.1 p.2 q.1 q.2)
  simpa only [Fintype.sum_prod_type] using this

lemma w651617 (P : w862380 x' w) (c : Fin (x' + 1)) : v468098 (fun q : Bool × Bool × w433119 x' w => q.2.1)
    (w + 2 * ((x' + 1 - c) * w)) fun y => hat P c (w719550 y) := by
  have key : ∀ θ t₀ t₁, v468098 (fun q : Bool × Bool × w433119 x' w => q.2.1) (0 + 0) fun y =>
      (∑ f₀, P c 0 θ (fun q => y (false, false, q)) f₀ t₀ * P c 1 θ (fun q => y (true, false, q)) f₀ t₁) *
        ∑ f₁, P c 2 θ (fun q => y (true, true, q)) f₁ t₁ * P c 3 θ (fun q => y (false, true, q)) f₁ t₀ :=
    fun θ t₀ t₁ => (w803855 (fun q : w433119 x' w => ((false, false, q) : Bool × Bool × w433119 x' w)) (fun q => (true, false, q))
      false (fun _ => rfl) (fun _ => rfl) fun a b => ∑ f₀, P c 0 θ a f₀ t₀ * P c 1 θ b f₀ t₁).mul
      (w803855 (fun q : w433119 x' w => ((true, true, q) : Bool × Bool × w433119 x' w)) (fun q => (false, true, q))
      true (fun _ => rfl) (fun _ => rfl) fun a b => ∑ f₁, P c 2 θ a f₁ t₁ * P c 3 θ b f₁ t₀)
  refine ((w839760 fun θ => w839760 fun t₀ => w839760 fun t₁ => key θ t₀ t₁).congr fun y => ?_).mono
    (le_of_eq ?_)
  · simp only [hat]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [w171038]
    refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_mul_sum]
    simp only [w719550, mul_assoc]
    rfl
  · simp [Fintype.card_prod, w433119]
    ring

lemma w238090 (G : (Fin 4 → w433119 x' w → F) → w654877) : v468098 (fun q : Bool × Bool × w433119 x' w => q.2.1) (2 * (x' * w))
    fun y => G (w719550 y) := by
  have h := w038252 (sd := fun q : Bool × Bool × w433119 x' w => q.2.1)
    (fun a : Bool × w433119 x' w => ((a.1, true, a.2) : Bool × Bool × w433119 x' w)) true (fun _ => rfl)
    (T := fun u y => G ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => u (true, q),
      fun q => u (false, q)])
    fun u => w803855 (fun q : w433119 x' w => ((false, false, q) : Bool × Bool × w433119 x' w)) (fun q => (true, false, q))
      false (fun _ => rfl) (fun _ => rfl) fun a b => G ![a, b, fun q => u (true, q), fun q => u (false, q)]
  refine (h.congr fun y => rfl).mono (le_of_eq ?_)
  simp [Fintype.card_prod, w433119]

section
variable (e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1)) (e' : Bool × Fin x' ↪ Fin (2 * x + 1))

def w292827 : Fin (x' + 1) ⊕ Bool → Bool ⊕ Fin (2 * x + 1) → F :=
  Sum.elim (fun c => v657578 none (e c)) fun h => v657578 (some h) e'
lemma w757082 (c) : wt (w292827 e e' (.inl c)) = 2 * c + 1 := by
  simp only [w292827, Sum.elim_inl]
  rw [w305756 _ (e c).injective, w628751]
  simp [Fintype.card_option, Fintype.card_prod]
lemma w086995 : (w292827 e e').Injective := by
  rintro (c | h) (c' | h') H
  · have := congrArg wt H
    rw [w757082, w757082] at this
    exact congrArg _ (Fin.ext (by omega))
  · simp only [w292827, Sum.elim_inl, Sum.elim_inr] at H
    exact absurd (w812218 H) (by simp)
  · simp only [w292827, Sum.elim_inl, Sum.elim_inr] at H
    exact absurd (w812218 H) (by simp)
  · simp only [w292827, Sum.elim_inr] at H
    simpa using w812218 H

def w417967 (b : Bool) (a : Bool ⊕ Fin (2 * x + 1) → F) (θ : (Bool ⊕ Fin (2 * x + 1)) × Fin w → F)
    (y : Bool × w433119 x' w → F) : w654877 :=
  v777704 (w550917 a θ) * v918387 (w292827 e e') a
    (Sum.elim (fun c => w402175 S c b (w381627 (e c) θ) y) fun h => w353890 S h b (w381627 e' θ) y)

lemma w662098 (m) (y : Bool × Bool × w433119 x' w → F) :
    ∑ θ, ∏ b, w417967 S e e' b (w292827 e e' m) θ (fun q => y (b, q)) =
      m.elim (hat S.P · (w719550 y)) (S.G · (w719550 y)) := by
  rcases m with c | h
  · have key : ∀ θ, ∏ b, w417967 S e e' b (w292827 e e' (.inl c)) θ (fun q => y (b, q)) =
        v777704 (w550917 (v657578 none (e c)) θ) * ∏ b, w402175 S c b (w381627 (e c) θ) (fun q => y (b, q)) := by
      intro θ
      simp only [w417967, w139670 (w086995 e e'), Sum.elim_inl, Fintype.prod_bool]
      simp only [w292827, Sum.elim_inl]
      by_cases hj : w550917 (v657578 none (e c)) θ
      · simp only [w147641 hj, one_mul]
      · simp only [w689352 hj, zero_mul]
    rw [Finset.sum_congr rfl fun θ _ => key θ, w656708 none (e c).injective (fun z => ∏ b, w402175 S c b z (fun q => y (b, q))), w966566]
    rfl
  · have key : ∀ θ, ∏ b, w417967 S e e' b (w292827 e e' (.inr h)) θ (fun q => y (b, q)) =
        v777704 (w550917 (v657578 (some h) e') θ) * ∏ b, w353890 S h b (w381627 e' θ) (fun q => y (b, q)) := by
      intro θ
      simp only [w417967, w139670 (w086995 e e'), Sum.elim_inr, Fintype.prod_bool]
      simp only [w292827, Sum.elim_inr]
      by_cases hj : w550917 (v657578 (some h) e') θ
      · simp only [w147641 hj, one_mul]
      · simp only [w689352 hj, zero_mul]
    rw [Finset.sum_congr rfl fun θ _ => key θ, w656708 (some h) e'.injective (fun z => ∏ b, w353890 S h b z (fun q => y (b, q))), w740867]
    rfl

lemma w280089 {b a θ y} (h : w417967 S e e' b a θ y ≠ 0) : w550917 a θ ∧ ∃ m, a = w292827 e e' m := by
  have h1 := left_ne_zero_of_mul h
  refine ⟨by_contra fun hj => h1 (w689352 hj), w493101 (right_ne_zero_of_mul h)⟩
lemma w771084 {a} {y : Bool × Bool × w433119 x' w → F}
    (h : ∑ θ, ∏ b, w417967 S e e' b a θ (fun q => y (b, q)) ≠ 0) : ∃ m, a = w292827 e e' m := by
  obtain ⟨θ, -, hθ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (w280089 S e e' fun h0 => hθ (Finset.prod_eq_zero (mem_univ true) h0)).2
end

include S in
theorem w918998 (hx : x' ≤ x) (hs : w ≤ s) : v905648 D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1) := fun c =>
    (Function.Embedding.nonempty_of_card_le (by have := c.2; simp [Fintype.card_option]; omega)).some
  have e' : Bool × Fin x' ↪ Fin (2 * x + 1) :=
    (Function.Embedding.nonempty_of_card_le (by simp; omega)).some
  have hG : ∀ b, w892023 D i (1000 * (x + 2) ^ 2 * (s + 1))
      fun v : ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × w433119 x' w → F =>
        w417967 S e e' b (fun j => v (.inl (.inl j))) (fun q => v (.inl (.inr q))) fun q => v (.inr q) := by
    intro b
    refine ((w753171 (a := fun v : ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × w433119 x' w → F =>
        fun j => v (.inl (.inl j))) (θ := fun v q => v (.inl (.inr q))) (fun k => w843220.v910903 _) fun k => w843220.v910903 _).mul
      (w877298 (w142773 := w292827 e e') (s := (2 * x' + 3) * s) (a := fun v j => v (.inl (.inl j)))
        (B := fun v => Sum.elim (fun c => w402175 S c b (w381627 (e c) fun q => v (.inl (.inr q))) fun q => v (.inr q))
          fun h => w353890 S h b (w381627 e' fun q => v (.inl (.inr q))) fun q => v (.inr q))
        (fun k => w843220.v910903 _) fun m => ?_)).mono ?_ fun v => rfl
    · rcases m with c | t
      · exact w291299 (ι := ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × w433119 x' w)
          S hs c b (fun k => w843220.v910903 (.inl (.inr (.inr (e c k.1), k.2)))) fun k => w843220.v910903 (.inr k)
      · exact w353179 (ι := ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × w433119 x' w)
          S hs t b (fun k => w843220.v910903 (.inl (.inr (.inr (e' k.1), k.2)))) fun k => w843220.v910903 (.inr k)
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      calc _ ≤ (2 + (2 * x + 1)) * s + ((x + 1 + 2) * (x + 1 + 2 + 11 + 10 * (2 + (2 * x + 1) + (2 * x + 3) * s)) + 11) := by
            gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x * x * s), Nat.zero_le (x * s), Nat.zero_le (x * x)]
  refine ⟨fun b v => w417967 S e e' b (fun j => v (.inl (.inl j))) (fun q => v (.inl (.inr q))) fun q => v (.inr q),
    fun b => (hG b).1, fun b y => (hG b).2 y, ?_, ?_, ?_⟩
  · intro b a θ y h
    obtain ⟨w513829, m, hm⟩ := w280089 S e e' h
    replace hm : a = w292827 e e' m := hm
    subst hm
    refine ⟨fun j k hj => w513829 (j, k) (Or.inl hj), ?_⟩
    rcases m with c | t
    · simp [w292827, w628751]
    · simp [w292827, w768856]
  · intro y
    have hI : (∀ b k, y (b, false, k) = y (!b, true, k)) ↔ (w719550 y 0 = w719550 y 2 ∧ w719550 y 1 = w719550 y 3) := by
      constructor
      · intro h
        exact ⟨funext fun k => h false k, funext fun k => h true k⟩
      · rintro ⟨h0, h1⟩ (_ | _) k
        · exact congrFun h0 k
        · exact congrFun h1 k
    convert S.w881442 (w719550 y) using 1
    funext t
    refine (w972998 (f := fun a => v777704 (w933563 a t) * ∑ θ, ∏ b, w417967 S e e' b a θ fun q => y (b, q))
      (w086995 e e') fun a ha => w771084 S e e' (right_ne_zero_of_mul ha)).trans ?_
    simp only [w662098]
    rw [Fintype.sum_sum_type]
    simp only [w292827, Sum.elim_inl, Sum.elim_inr, w042307]
    exact w023484 t _ _
  · intro a
    by_cases ha : ∃ m, a = w292827 e e' m
    · obtain ⟨m, rfl⟩ := ha
      rcases m with c | t
      · refine ((w651617 S.P c).congr fun y => w662098 S e e' (.inl c) y).mono (le_of_eq ?_)
        rw [w757082]
        simp only [w292827, Sum.elim_inl, w628751]
        push_cast
        ring
      · refine ((w238090 (S.G t)).congr fun y => w662098 S e e' (.inr t) y).mono ?_
        simp only [w292827, Sum.elim_inr]
        rw [w305756 _ e'.injective, w768856]
        have h1 : (x' : ℝ) ≤ x := by exact_mod_cast hx
        have h2 := mul_nonneg (sub_nonneg.2 h1) (Nat.cast_nonneg (α := ℝ) w)
        simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        push_cast
        nlinarith
    · refine v468098.v665726.congr fun y => ?_
      by_contra w713276
      exact ha (w771084 S e e' w713276)

end
end w357961.v810778.w617791
