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
  have k : ∀ (v : Fin 4) (e : Bool), w892023 D i s fun u : ι ⊕ w433119 (x' + 1 - c) w → F =>
      S.P c v (fun k => z (fun j => u (.inl j)) (none, k)) (fun q => y (fun j => u (.inl j)) (e, q))
        (fun q => z (fun j => u (.inl j)) (some (e, q.1), q.2)) fun q => u (.inr q) := fun v e =>
    S.w209694 c v (fun _ => (hz _).w876644 _) (fun _ => (hy _).w876644 _) (fun _ => (hz _).w876644 _) fun _ => .v910903 _
  refine ((k (cond b 1 0) false).mul (k (cond b 2 3) true)).v078602.mono ?_ fun _ => rfl
  have : (x' + 1 - c) * w ≤ (x' + 1) * s := Nat.mul_le_mul (Nat.sub_le ..) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma w353179 (hs : w ≤ s) (h b : Bool) {z : (ι → F) → (Bool × Fin x') × Fin w → F}
    {y : (ι → F) → Bool × w433119 x' w → F} (hz : ∀ k, w843220 (z · k)) (hy : ∀ k, w843220 (y · k)) :
    w892023 D i ((2 * x' + 3) * s) fun u => w353890 S h b (z u) (y u) := by
  cases b
  · refine (S.w122306 h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, hz _, hz _, hy _]
  · refine (w892023.v017853 (w174327 hz fun _ => hy _)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (2 * x') hs]

lemma w685148 {A B : Type} [Fintype A] [Fintype B] (H : (B → F) → (A × B → F) → (A × B → F) → w654877) :
    ∑ z : Option (Bool × A) × B → F, H (fun k => z (none, k)) (fun q => z (some (false, q.1), q.2))
      (fun q => z (some (true, q.1), q.2)) = ∑ θ, ∑ f₀, ∑ f₁, H θ f₀ f₁ := by
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun z => (fun k => z (none, k), fun q => z (some (false, q.1), q.2),
    fun q => z (some (true, q.1), q.2)), fun u q => q.1.elim (u.1 q.2) fun a => cond a.1 u.2.2 u.2.1 (a.2, q.2),
    fun z => funext ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  rintro ⟨_ | ⟨_ | _, a⟩, k⟩ <;> rfl

lemma w966566 (c : Fin (x' + 1)) (y : Bool × Bool × w433119 x' w → F) :
    ∑ z, ∏ b, w402175 S c b z (fun q => y (b, q)) = hat S.P c (w719550 y) := by
  rw [hat, ← w685148]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.prod_bool, mul_comm, w402175, w402175, Fintype.sum_mul_sum]
  refine sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  simp only [w719550, cond, Matrix.cons_val]
  ring

lemma w740867 (h : Bool) (y : Bool × Bool × w433119 x' w → F) :
    ∑ z, ∏ b, w353890 S h b z (fun q => y (b, q)) = S.G h (w719550 y) := by
  simp only [Fintype.prod_bool, w353890, cond, w967944]
  rfl

lemma w171038 {A B : Type} [Fintype A] [Fintype B] (H : A → A → B → B → w654877) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1), fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

lemma w651617 (P : w862380 x' w) (c : Fin (x' + 1)) : v468098 (fun q : Bool × Bool × w433119 x' w => q.2.1)
    (w + 2 * ((x' + 1 - c) * w)) fun y => hat P c (w719550 y) := by
  refine ((w839760 fun θ => w839760 fun t₀ => w839760 fun t₁ =>
    (w803855 (fun q => (false, false, q)) (fun q => (true, false, q)) false (fun _ => rfl) (fun _ => rfl)
      fun X₀ X₁ => ∑ f, P c 0 θ X₀ f t₀ * P c 1 θ X₁ f t₁).mul
    (w803855 (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => ∑ f, P c 2 θ X₂ f t₁ * P c 3 θ X₃ f t₀)).mono (le_of_eq ?_)).congr fun y => ?_
  · simp [Nat.cast_sub c.2.le]; ring
  · refine sum_congr rfl fun θ _ => (w171038 _).trans ?_
    simp only [Fintype.sum_mul_sum, mul_assoc]
    rfl

lemma w238090 (G : (Fin 4 → w433119 x' w → F) → w654877) : v468098 (fun q : Bool × Bool × w433119 x' w => q.2.1) (2 * (x' * w))
    fun y => G (w719550 y) :=
  (w038252 (fun q : Bool × w433119 x' w => (q.1, false, q.2)) false (fun _ => rfl) fun u =>
    w803855 (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => G ![fun q => u (false, q), fun q => u (true, q), X₂, X₃]).mono (by simp)

section
variable (e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1)) (e' : Bool × Fin x' ↪ Fin (2 * x + 1))

def w292827 : Fin (x' + 1) ⊕ Bool → Bool ⊕ Fin (2 * x + 1) → F :=
  Sum.elim (fun c => v657578 none (e c)) fun h => v657578 (some h) e'
lemma w757082 (c) : wt (w292827 e e' (.inl c)) = 2 * c + 1 := by
  simp [w292827, w305756 none (e c).injective, w628751]
lemma w086995 : (w292827 e e').Injective := by
  rintro (c | h) (c' | h') k
  · have := (w757082 e e' c).symm.trans ((congrArg wt k).trans (w757082 e e' c'))
    exact congrArg _ (Fin.ext (by omega))
  · cases w812218 k
  · cases w812218 k
  · cases w812218 k; rfl

def w417967 (b : Bool) (a : Bool ⊕ Fin (2 * x + 1) → F) (θ : (Bool ⊕ Fin (2 * x + 1)) × Fin w → F)
    (y : Bool × w433119 x' w → F) : w654877 :=
  v777704 (w550917 a θ) * v918387 (w292827 e e') a
    (Sum.elim (fun c => w402175 S c b (w381627 (e c) θ) y) fun h => w353890 S h b (w381627 e' θ) y)

lemma w662098 (m) (y : Bool × Bool × w433119 x' w → F) :
    ∑ θ, ∏ b, w417967 S e e' b (w292827 e e' m) θ (fun q => y (b, q)) =
      m.elim (hat S.P · (w719550 y)) (S.G · (w719550 y)) := by
  simp only [w417967, w139670 (w086995 e e'), prod_mul_distrib, w781523, forall_const]
  rcases m with c | h
  · exact (w656708 none (e c).injective fun z => ∏ b, w402175 S c b z fun q => y (b, q)).trans (w966566 ..)
  · exact (w656708 (some h) e'.injective fun z => ∏ b, w353890 S h b z fun q => y (b, q)).trans (w740867 ..)

lemma w280089 {b a θ y} (h : w417967 S e e' b a θ y ≠ 0) : w550917 a θ ∧ ∃ m, a = w292827 e e' m :=
  ⟨w703454 (left_ne_zero_of_mul h), w493101 (right_ne_zero_of_mul h)⟩
lemma w771084 {a} {y : Bool × Bool × w433119 x' w → F}
    (h : ∑ θ, ∏ b, w417967 S e e' b a θ (fun q => y (b, q)) ≠ 0) : ∃ m, a = w292827 e e' m :=
  let ⟨_, _, k⟩ := exists_ne_zero_of_sum_ne_zero h
  (w280089 S e e' (fun q => k (prod_eq_zero (mem_univ false) q))).2
end

include S in
theorem w918998 (hx : x' ≤ x) (hs : w ≤ s) : v905648 D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have e := fun c : Fin (x' + 1) => (Function.Embedding.nonempty_of_card_le (α := Option (Bool × Fin c))
    (β := Fin (2 * x + 1)) (by simp; omega)).some
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin x') (β := Fin (2 * x + 1)) (by simp; omega)
  have w917848 : ∀ b, w892023 D i (1000 * (x + 2) ^ 2 * (s + 1)) fun u : (_ ⊕ _) ⊕ _ → F => w417967 S e e' b
      (fun j => u (.inl (.inl j))) (fun q => u (.inl (.inr q))) fun q => u (.inr q) := fun b => by
    refine ((w753171 (fun _ => .v910903 _) fun _ => .v910903 _).mul (w877298 (s := (2 * x' + 3) * s) (fun _ => .v910903 _)
      ?_)).mono ?_ fun _ => rfl
    · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      exacts [w291299 S hs c b (fun _ => .v910903 _) fun _ => .v910903 _,
        w353179 S hs h b (fun _ => .v910903 _) fun _ => .v910903 _]
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      calc _ ≤ (2 + (2 * x + 1)) * s +
            ((x + 1 + 2) * (x + 1 + 2 + 11 + 10 * (2 + (2 * x + 1) + (2 * x + 3) * s)) + 11) := by gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]
  refine ⟨_, fun b => (w917848 b).1, fun b => (w917848 b).2, fun b a θ y h => ?_, fun y => ?_, fun a => ?_⟩
  · obtain ⟨h1, m, rfl⟩ := w280089 S e e' (a := a) (θ := θ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), ?_⟩
    rcases m with c | h
    exacts [(w628751 _).trans_le zero_le_one, (w768856 ..).le]
  · have := S.w881442 (w719550 y)
    convert this using 1
    · simp [w719550, funext_iff]
    · funext t
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [w972998 (w086995 e e') fun a h => w771084 S e e' (right_ne_zero_of_mul h)]
      simp only [w662098, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      simp only [w292827, Sum.elim_inl, Sum.elim_inr, w042307, w023484]
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ m, a = w292827 e e' m
    swap
    · exact v468098.v665726.congr fun y => by_contra fun k => q (w771084 S e e' k)
    obtain ⟨c | h, rfl⟩ := q
    · refine ((w651617 S.P c).mono (le_of_eq ?_)).congr fun y => w662098 ..
      rw [w757082, show w573381 (w292827 e e' (.inl c)) = 0 from w628751 _]
      push_cast; ring
    · refine ((w238090 (S.G h)).mono ?_).congr fun y => w662098 ..
      have h1 : w573381 (w292827 e e' (.inr h)) = 1 := w768856 ..
      have h2 : wt (w292827 e e' (.inr h)) = _ := w305756 _ e'.injective
      have h3 : (x' : ℝ) * w ≤ x * w := by gcongr
      rw [h2, w768856, h1]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      push_cast
      nlinarith [w.cast_nonneg (α := ℝ)]

end
end w357961.v810778.w617791
