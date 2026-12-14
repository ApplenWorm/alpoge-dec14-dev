module

public import P.M17604
public import P.M01060

@[expose] public section

namespace w357961.v810778.w617791
open Finset w933934 Classical
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val] {D i x w s : ℕ} {p : w049791}

abbrev w862380 (x w : ℕ) := (c : Fin (x + 1)) → Fin 4 → (Fin w → F) → (w433119 x w → F) → (w433119 c w → F) →
  (w433119 (x + 1 - c) w → F) → w654877

def hat (P : w862380 x w) (c : Fin (x + 1)) (X : Fin 4 → w433119 x w → F) : w654877 :=
  ∑ θ, ∑ f₀, ∑ f₁, ∑ t₀, ∑ t₁,
    P c 0 θ (X 0) f₀ t₀ * P c 1 θ (X 1) f₀ t₁ * P c 2 θ (X 2) f₁ t₁ * P c 3 θ (X 3) f₁ t₀

structure w599178 (D i : ℕ) (p : w049791) (x w s : ℕ) where
  P : w862380 x w
  G : Bool → (Fin 4 → w433119 x w → F) → w654877
  w209694 : ∀ {ι : Type} [Nonempty ι] (c : Fin (x + 1)) v {θ : (ι → F) → Fin w → F} {X : (ι → F) → w433119 x w → F}
    {f : (ι → F) → w433119 c w → F} {t : (ι → F) → w433119 (x + 1 - c) w → F},
    (∀ k, w843220 (θ · k)) → (∀ k, w843220 (X · k)) → (∀ k, w843220 (f · k)) → (∀ k, w843220 (t · k)) →
    w892023 D i s fun z => P c v (θ z) (X z) (f z) (t z)
  w963914 : ∀ {ι : Type} b {X : (ι → F) → Fin 4 → w433119 x w → F}, (∀ v k, w843220 (X · v k)) → w516496 s fun z => G b (X z)
  w853317 : ∀ b X, w225675 D (G b X) ≤ 2 ^ (2 * s)
  w881442 : ∀ X, w279396 D i p (X 0 = X 2 ∧ X 1 = X 3) fun st => st.elim (∑ c, hat P c X) (G · X)

lemma w599178.w122306 (S : w599178 D i p x w s) {ι : Type} (b) {X : (ι → F) → Fin 4 → w433119 x w → F}
    (h : ∀ v k, w843220 (X · v k)) : w892023 D i s fun z => S.G b (X z) :=
  ⟨S.w963914 b h, fun z => ⟨(S.w881442 (X z)).f670928 (some b), S.w853317 ..⟩⟩

lemma w357666 {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → w654877)
    (h : ∀ y, H y ≠ 0 → ∀ q, (¬ ∃ a, e a = q) → y q = 0) : ∑ y, H y = ∑ y, H (Function.extend e y 0) := by
  rw [← w585228]
  refine sum_congr rfl fun y _ => ?_
  by_cases q : H y = 0
  · simp [q]
  · rw [w147641 (h y q), one_mul]

lemma w372135 {A A' B : Type} [Fintype A] [Fintype A'] [Fintype B] (e : A ↪ B) (e' : A' ↪ B)
    (H : (B → F) → (B → F) → (B → F) → (B → F) → w654877) (h : ∀ a b c d, H a b c d ≠ 0 →
      (∀ q, (¬ ∃ a, e a = q) → a q = 0 ∧ b q = 0) ∧ ∀ q, (¬ ∃ a, e' a = q) → c q = 0 ∧ d q = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, H a b c d = ∑ a, ∑ b, ∑ c, ∑ d, H (Function.extend e a 0) (Function.extend e b 0)
      (Function.extend e' c 0) (Function.extend e' d 0) := by
  have ex : ∀ {f : (B → F) → w654877}, ∑ y, f y ≠ 0 → ∃ y, f y ≠ 0 := fun h =>
    (exists_ne_zero_of_sum_ne_zero h).imp fun _ => And.right
  refine (w357666 e _ fun a k q hq => ?_).trans (sum_congr rfl fun a _ => (w357666 e _ fun b k q hq => ?_).trans
    (sum_congr rfl fun b _ => (w357666 e' _ fun c k q hq => ?_).trans
    (sum_congr rfl fun c _ => w357666 e' _ fun d k q hq => ((h _ _ _ _ k).2 q hq).2)))
  · obtain ⟨b, k⟩ := ex k; obtain ⟨c, k⟩ := ex k; obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).1 q hq).1
  · obtain ⟨c, k⟩ := ex k; obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).1 q hq).2
  · obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).2 q hq).1

lemma w670596 {α : Type} [Fintype α] (H : α → α → α → α → w654877) :
    ∑ u : Fin 4 → α, H (u 0) (u 1) (u 2) (u 3) = ∑ a, ∑ b, ∑ c, ∑ d, H a b c d := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u 0, u 1, u 2, u 3), fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2],
    fun u => by ext j : 1; fin_cases j <;> rfl, fun _ => rfl⟩ _ _ fun _ => rfl

def lo (c : Fin (x + 1)) : w433119 c w ↪ w433119 (x + 1) w :=
  (Fin.castLEEmb c.2.le).prodMap (.refl _)
def v579514 (c : Fin (x + 1)) : w433119 (x + 1 - c) w ↪ w433119 (x + 1) w :=
  ⟨fun q => (⟨c + q.1, by omega⟩, q.2), fun q q' h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) h.2⟩
lemma w091027 {c : Fin (x + 1)} {q : w433119 (x + 1) w} (h : q.1.1 < c.1) : ∃ a, lo c a = q := ⟨(⟨q.1, h⟩, q.2), rfl⟩
lemma w942390 {c : Fin (x + 1)} {q : w433119 (x + 1) w} (h : ¬ q.1.1 < c.1) : ∃ a, v579514 c a = q :=
  ⟨(⟨q.1 - c, by omega⟩, q.2), Prod.ext (Fin.ext (Nat.add_sub_cancel' (not_lt.1 h))) rfl⟩

lemma w046022 {α β ι : Type} [Nonempty ι] (e : α → β) {f : (ι → F) → α → F} (hf : ∀ k, w843220 (f · k)) (b) :
    w843220 fun z => Function.extend e (f z) 0 b := w843220.v740925 (fun _ => hf _) fun _ => .const _

theorem w578133 (h : w483981 D i p x w s) : Nonempty (w599178 D i p x w s) := by
  obtain ⟨A, G, hA, hG, n746359, w043592, -, supp, w881442⟩ := h
  let A' := fun c v θ X (f t : w433119 (x + 1) w → F) => A c v (Sum.elim θ (Sum.elim X fun q => cond q.1 t f q.2))
  have s0 : ∀ c v θ X f t, A' c v θ X f t ≠ 0 → ∀ q, (¬ ∃ a, lo c a = q) → f q = 0 := fun c v θ X f t h q hq =>
    supp c v _ h false q (by simpa using mt w091027 hq)
  have s1 : ∀ c v θ X f t, A' c v θ X f t ≠ 0 → ∀ q, (¬ ∃ a, v579514 c a = q) → t q = 0 := fun c v θ X f t h q hq =>
    supp c v _ h true q (by simpa using mt w942390 hq)
  refine ⟨fun c v θ X f t => A' c v θ X (Function.extend (lo c) f 0) (Function.extend (v579514 c) t 0),
    fun b X => G b fun q => X q.1 q.2, fun c v _ _ _ _ h1 h2 h3 h4 => w892023.comp ⟨hA c v, n746359 c v⟩ ?_,
    fun b _ h => (hG b).comp fun q => h q.1 q.2, fun b X => w043592 b _, fun X => ?_⟩
  · rintro (k | k | ⟨_ | _, k⟩)
    exacts [h1 k, h2 k, w046022 _ h3 k, w046022 _ h4 k]
  have := w881442 fun q => X q.1 q.2
  simp only [← funext_iff] at this
  convert this using 2 with st
  rcases st with _ | b
  swap; · rfl
  refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => ?_
  have e : ∀ u : Fin 4 → w433119 (x + 1) w → F, ∏ v, A c v (Sum.elim θ (Sum.elim (X v) fun q => u (w055375 v q.1) q.2)) =
      A' c 0 θ (X 0) (u 0) (u 2) * A' c 1 θ (X 1) (u 0) (u 3) * A' c 2 θ (X 2) (u 1) (u 3) *
        A' c 3 θ (X 3) (u 1) (u 2) := fun u => by
    have k : ∀ v, (fun q : Bool × w433119 (x + 1) w => u (w055375 v q.1) q.2) =
        fun q => cond q.1 (u (w055375 v true)) (u (w055375 v false)) q.2 := fun v => funext fun ⟨b, k⟩ => by cases b <;> rfl
    simp only [k, Fin.prod_univ_four]
    rfl
  simp only [e]
  rw [w670596 fun a b c' d => A' c 0 θ (X 0) a c' * A' c 1 θ (X 1) a d * A' c 2 θ (X 2) b d * A' c 3 θ (X 3) b c',
    w372135 (lo c) (v579514 c) _ fun a b c' d h => ?_]
  simp only [ne_eq, mul_eq_zero, not_or] at h
  exact ⟨fun q hq => ⟨s0 _ _ _ _ _ _ h.1.1.1 q hq, s0 _ _ _ _ _ _ h.2 q hq⟩,
    fun q hq => ⟨s1 _ _ _ _ _ _ h.2 q hq, s1 _ _ _ _ _ _ h.1.2 q hq⟩⟩

end
end w357961.v810778.w617791
