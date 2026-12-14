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
  ⟨S.w963914 b h, fun z => ⟨(S.w881442 (X z)).f670928 (some b), S.w853317 b (X z)⟩⟩

lemma w357666 {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → w654877)
    (h : ∀ y, H y ≠ 0 → ∀ q, (¬ ∃ a, e a = q) → y q = 0) : ∑ y, H y = ∑ y, H (Function.extend e y 0) := by
  rw [← w585228]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : H y = 0
  · simp [hy]
  · rw [w147641 (h y hy), one_mul]

lemma w372135 {A A' B : Type} [Fintype A] [Fintype A'] [Fintype B] (e : A ↪ B) (e' : A' ↪ B)
    (H : (B → F) → (B → F) → (B → F) → (B → F) → w654877) (h : ∀ a b c d, H a b c d ≠ 0 →
      (∀ q, (¬ ∃ a, e a = q) → a q = 0 ∧ b q = 0) ∧ ∀ q, (¬ ∃ a, e' a = q) → c q = 0 ∧ d q = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, H a b c d = ∑ a, ∑ b, ∑ c, ∑ d, H (Function.extend e a 0) (Function.extend e b 0)
      (Function.extend e' c 0) (Function.extend e' d 0) := by
  refine (w357666 e (fun a => ∑ b, ∑ c, ∑ d, H a b c d) fun a ha q hq => ?_).trans
    (sum_congr rfl fun a _ => ?_)
  · obtain ⟨b, -, hb⟩ := exists_ne_zero_of_sum_ne_zero ha
    obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hb
    obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hc
    exact ((h _ _ _ _ hd).1 q hq).1
  refine (w357666 e (fun b => ∑ c, ∑ d, H _ b c d) fun b hb q hq => ?_).trans
    (sum_congr rfl fun b _ => ?_)
  · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hb
    obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hc
    exact ((h _ _ _ _ hd).1 q hq).2
  refine (w357666 e' (fun c => ∑ d, H _ _ c d) fun c hc q hq => ?_).trans
    (sum_congr rfl fun c _ => w357666 e' _ fun d hd q hq => ((h _ _ _ _ hd).2 q hq).2)
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hc
  exact ((h _ _ _ _ hd).2 q hq).1

lemma w670596 {α : Type} [Fintype α] (H : α → α → α → α → w654877) :
    ∑ u : Fin 4 → α, H (u 0) (u 1) (u 2) (u 3) = ∑ a, ∑ b, ∑ c, ∑ d, H a b c d := by
  let e : (Fin 4 → α) ≃ α × α × α × α :=
    ⟨fun u => (u 0, u 1, u 2, u 3), fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2],
      fun u => by ext i; fin_cases i <;> rfl, fun _ => rfl⟩
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

def lo (c : Fin (x + 1)) : w433119 c w ↪ w433119 (x + 1) w :=
  (Fin.castLEEmb c.2.le).prodMap (.refl _)
def v579514 (c : Fin (x + 1)) : w433119 (x + 1 - c) w ↪ w433119 (x + 1) w :=
  ⟨fun q => (⟨c + q.1, by omega⟩, q.2), fun q q' h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) h.2⟩
lemma w091027 {c : Fin (x + 1)} {q : w433119 (x + 1) w} (h : q.1.1 < c.1) : ∃ a, lo c a = q :=
  ⟨(⟨_, h⟩, q.2), rfl⟩
lemma w942390 {c : Fin (x + 1)} {q : w433119 (x + 1) w} (h : ¬ q.1.1 < c.1) : ∃ a, v579514 c a = q :=
  ⟨(⟨q.1.1 - c, by omega⟩, q.2), Prod.ext (Fin.ext (show (c : ℕ) + (q.1.1 - c) = q.1.1 by omega)) rfl⟩

lemma w046022 {α β ι : Type} [Nonempty ι] (e : α → β) {f : (ι → F) → α → F} (hf : ∀ k, w843220 (f · k)) (b) :
    w843220 fun z => Function.extend e (f z) 0 b := by
  unfold Function.extend
  exact Comp.w843220.v740925 (fun _ => hf _) fun _ => Comp.w843220.const 0

theorem w578133 (h : w483981 D i p x w s) : Nonempty (w599178 D i p x w s) := by
  obtain ⟨A, G, hA, hG, w190548, w875819, -, hz, hT⟩ := h
  refine ⟨{
    P := fun c v θ X f t => A c v (Sum.elim θ (Sum.elim X fun q =>
      cond q.1 (Function.extend (v579514 c) t 0 q.2) (Function.extend (lo c) f 0 q.2)))
    G := fun b X => G b fun q => X q.1 q.2
    w209694 := fun {ι} [Nonempty ι] c v {θ X f t} hθ hX hf ht => w892023.comp ⟨hA c v, w190548 c v⟩ <| by
      rintro (k | k | ⟨_ | _, j⟩)
      · exact hθ k
      · exact hX k
      · exact w046022 (lo c) hf j
      · exact w046022 (v579514 c) ht j
    w963914 := fun {ι} b {X} hX => (hG b).comp fun q => hX q.1 q.2
    w853317 := fun b X => w875819 b _
    w881442 := fun X => ?_ }⟩
  refine (congrArg₂ (w279396 D i p) (propext ?_) (funext ?_)).mpr (hT fun q => X q.1 q.2)
  · exact ⟨fun ⟨h₁, h₂⟩ => ⟨congrFun h₁, congrFun h₂⟩, fun ⟨h₁, h₂⟩ => ⟨funext h₁, funext h₂⟩⟩
  rintro (_ | b)
  · refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => ?_
    let H : (w433119 (x + 1) w → F) → (w433119 (x + 1) w → F) → (w433119 (x + 1) w → F) → (w433119 (x + 1) w → F) → w654877 :=
      fun a b t₀ t₁ =>
        A c 0 (Sum.elim θ (Sum.elim (X 0) fun q => cond q.1 (t₀ q.2) (a q.2))) *
        A c 1 (Sum.elim θ (Sum.elim (X 1) fun q => cond q.1 (t₁ q.2) (a q.2))) *
        A c 2 (Sum.elim θ (Sum.elim (X 2) fun q => cond q.1 (t₁ q.2) (b q.2))) *
        A c 3 (Sum.elim θ (Sum.elim (X 3) fun q => cond q.1 (t₀ q.2) (b q.2)))
    have hs : ∀ a b t₀ t₁, H a b t₀ t₁ ≠ 0 → (∀ q, (¬ ∃ r, lo c r = q) → a q = 0 ∧ b q = 0) ∧
        ∀ q, (¬ ∃ r, v579514 c r = q) → t₀ q = 0 ∧ t₁ q = 0 := by
      intro a b t₀ t₁ hH
      have h₂ := left_ne_zero_of_mul hH
      have h₁ := left_ne_zero_of_mul h₂
      have h₀ := left_ne_zero_of_mul h₁
      replace h₁ := right_ne_zero_of_mul h₁
      replace h₂ := right_ne_zero_of_mul h₂
      have lo' : ∀ q : w433119 (x + 1) w, (¬ ∃ r, lo c r = q) → (q.1.1 < c.1 ↔ false = true) := fun q hq =>
        ⟨fun hl => (hq (w091027 hl)).elim, fun h => nomatch h⟩
      have hi' : ∀ q : w433119 (x + 1) w, (¬ ∃ r, v579514 c r = q) → (q.1.1 < c.1 ↔ true = true) := fun q hq =>
        ⟨fun _ => rfl, fun _ => by_contra fun hn => hq (w942390 hn)⟩
      exact ⟨fun q hq => ⟨hz c 0 _ h₀ false q (lo' q hq), hz c 2 _ h₂ false q (lo' q hq)⟩,
        fun q hq => ⟨hz c 0 _ h₀ true q (hi' q hq), hz c 1 _ h₁ true q (hi' q hq)⟩⟩
    refine ((w372135 (lo c) (v579514 c) H hs).symm.trans (w670596 H).symm).trans
      (sum_congr rfl fun u _ => ?_)
    simp only [H, Fin.prod_univ_four]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_ <;>
      exact congrArg (A c _) (congrArg (Sum.elim θ) (congrArg (Sum.elim _)
        (funext fun ⟨b, j⟩ => by cases b <;> rfl)))
  · rfl

end
end w357961.v810778.w617791
