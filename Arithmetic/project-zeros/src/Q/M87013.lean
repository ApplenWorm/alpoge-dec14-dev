module
public import Q.M01956
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace w552359.w105355
open w933934
set_option linter.unusedSectionVars false

abbrev w359194 (u : ℕ) := List (v188849 u × Fin u)
def v015092 {u} (b : ZMod 2) (p : v188849 u) : v188849 (u + 1) := Fin.cons b p
def lift {u} (L : w359194 u) : w359194 (u + 1) := L.map fun l => (v015092 0 l.1, l.2.succ)
def v908000 : ∀ u, w359194 u
  | 0 => []
  | u + 1 => (v015092 1 0, 0) :: lift (v908000 u)
def v563531 : ∀ u, w359194 u
  | 0 => []
  | u + 1 => lift (v563531 u) ++ (v015092 1 1, 0) :: lift (v908000 u)
def w564904 : ∀ u, w359194 u
  | 0 => []
  | u + 1 => (v015092 1 1, 0) :: lift (w564904 u)
def val : ∀ {u}, v188849 u → ℕ
  | 0, _ => 0
  | u + 1, p => (p 0).val * 2 ^ u + val (Fin.tail p)

variable {u : ℕ} {α β : Type} [LinearOrder α] [LinearOrder β] {key : α → β}

private lemma w697365 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

lemma w031918 (a b) (p q : v188849 u) : v015092 a p + v015092 b q = v015092 (a + b) (p + q) := by
  funext i; induction i using Fin.cases <;> simp [v015092]
lemma w790632 {P : v188849 (u + 1) → Prop} (h0 : ∀ p, P (v015092 0 p)) (h1 : ∀ p, P (v015092 1 p)) (p) : P p := by
  rw [← Fin.cons_self_tail p]
  rcases w697365 (p 0) with h | h <;> rw [h]
  exacts [h0 _, h1 _]
lemma w331700 (p : v188849 u) : val (v015092 0 p) = val p := by
  simp [val, v015092]
lemma w117370 (p : v188849 u) : val (v015092 1 p) = 2 ^ u + val p := by
  simp [val, v015092, show (1 : ZMod 2).val = 1 from rfl]
lemma w542374 : (1 + 1 : ZMod 2) = 0 := by
  decide
lemma v511997 (p : v188849 u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => simp [val]
  | succ u ih =>
    rw [show (1 : v188849 (u + 1)) = v015092 1 1 from (Fin.cons_self_tail 1).symm]
    induction p using w790632 with
    | h0 p => rw [w031918, zero_add, w331700, w117370, pow_succ]; have := ih p; omega
    | h1 p => rw [w031918, w542374, w331700, w117370, pow_succ]; have := ih p; omega
lemma v767216 : val (0 : v188849 u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => rw [show (0 : v188849 (u + 1)) = v015092 0 0 from (Fin.cons_self_tail 0).symm, w331700, ih]

noncomputable def v872073 : w359194 u → (v188849 u → α) → v188849 u → α
  | [], it => it
  | l :: L, it => v872073 L (w085452 l it)
lemma w856995 (L L' : w359194 u) (it : v188849 u → α) : v872073 (L ++ L') it = v872073 L' (v872073 L it) := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => exact ih _
lemma w388253 (L L' : w359194 u) (it : v188849 u → α) (h : v424760 key (L ++ L') it) :
    v424760 key L' (v872073 L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
lemma w978155 (l : v188849 u × Fin u) (it : v188849 (u + 1) → α) (b) :
    (fun p => w085452 (v015092 0 l.1, l.2.succ) it (v015092 b p)) = w085452 l fun p => it (v015092 b p) := by
  funext p
  simp only [w085452, w031918, add_zero, show v015092 b p l.2.succ = p l.2 from Fin.cons_succ _ _ _]
lemma w408985 (L : w359194 u) (it : v188849 (u + 1) → α) (b p) :
    v872073 (lift L) it (v015092 b p) = v872073 L (fun p => it (v015092 b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih =>
    simp only [lift, List.map_cons, v872073] at ih ⊢
    rw [ih, w978155]
lemma w130096 (L : w359194 u) (it : v188849 (u + 1) → α) (b) (h : v424760 key (lift L) it) :
    v424760 key L fun p => it (v015092 b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    refine And.intro (fun p hp => ?_) (by rw [← w978155]; exact ih _ h.2)
    have := h.1 (v015092 b p); simp only [w031918, add_zero] at this; exact this hp
lemma w938564 (x p : v188849 u) (it : v188849 (u + 1) → α) :
    w085452 (v015092 1 x, 0) it (v015092 0 p) = min (it (v015092 0 p)) (it (v015092 1 (p + x))) := by
  have h0 : v015092 0 p 0 = 0 := Fin.cons_zero _ _
  simp only [w085452]; rw [h0, if_pos rfl, w031918, zero_add]
lemma w586911 (x p : v188849 u) (it : v188849 (u + 1) → α) :
    w085452 (v015092 1 x, 0) it (v015092 1 p) = max (it (v015092 1 p)) (it (v015092 0 (p + x))) := by
  have h0 : v015092 1 p 0 = 1 := Fin.cons_zero _ _
  simp only [w085452]; rw [h0, if_neg (by decide), w031918, w542374]

lemma w215911 (l) (it : v188849 u → α) (p) : ∃ q, w085452 l it p = it q := by
  unfold w085452
  split_ifs
  · rcases min_choice (it p) (it (p + l.1)) with h | h <;> exact ⟨_, h⟩
  · rcases max_choice (it p) (it (p + l.1)) with h | h <;> exact ⟨_, h⟩
lemma w398905 (L : w359194 u) (it : v188849 u → α) (p) : ∃ q, v872073 L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, hq⟩ := ih (w085452 l it)
    obtain ⟨r, hr⟩ := w215911 l it q
    exact ⟨r, hq.trans hr⟩
lemma w408806 (L : w359194 u) (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : v188849 u → α) (p) :
    ∃ q, it p = v872073 L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    have hl := hL l (by simp)
    have e : p + l.1 + l.1 = p := funext fun i => by simp [add_assoc, CharTwo.add_self_eq_zero]
    obtain ⟨r, hr⟩ : ∃ r, w085452 l it r = it p := by
      rcases le_total (it p) (it (p + l.1)) with h' | h' <;> rcases w697365 (p l.2) with h | h <;>
        [use p; use p + l.1; use p + l.1; use p] <;> simp +decide [w085452, h, hl, h', e]
    obtain ⟨q, hq⟩ := ih (fun l' h' => hL l' (by simp [h'])) (w085452 l it) r
    exact ⟨q, hr.symm.trans hq⟩

def v510295 (it : v188849 u → α) : Prop := ∀ p q, val p ≤ val q → it p ≤ it q
def w656522 (it : v188849 u → α) : Prop := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)

lemma v769418 {L : w359194 u} (ih : ∀ it : v188849 u → α, w656522 it → v510295 (v872073 L it)) (it : v188849 (u + 1) → α)
    (h0 : w656522 fun p => it (v015092 0 p)) (h1 : w656522 fun p => it (v015092 1 p))
    (h : ∀ t p q, t ≤ it (v015092 0 p) → t ≤ it (v015092 1 q)) : v510295 (v872073 (lift L) it) := by
  intro P Q hPQ
  induction P using w790632 <;> induction Q using w790632 <;>
    simp only [w408985, w331700, w117370] at hPQ ⊢ <;> rename_i p q
  · exact ih _ h0 p q hPQ
  · obtain ⟨p', hp⟩ := w398905 L (fun p => it (v015092 0 p)) p
    obtain ⟨q', hq⟩ := w398905 L (fun p => it (v015092 1 p)) q
    rw [hp, hq]; exact h _ p' q' le_rfl
  · have := v511997 q; omega
  · exact ih _ h1 p q (by omega)

lemma w593386 (u) : ∀ it : v188849 u → α, w656522 it → v510295 (v872073 (v908000 u) it) := by
  induction u with
  | zero => intro it _ p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it hb
    simp only [v908000, v872073]
    refine v769418 ih _ ?_ ?_ ?_ <;> simp only [w938564, w586911, add_zero]
    rotate_right
    · intro t p q hpq
      rcases hb t with ⟨a, b, hS | hS⟩ <;>
        simp only [le_min_iff, le_max_iff, hS, w331700, w117370] at hpq ⊢ <;>
        have := v511997 p <;> have := v511997 q <;> omega
    all_goals
      intro t
      rcases hb t with ⟨a, b, hS | hS⟩ <;> simp only [le_min_iff, le_max_iff, hS, w331700, w117370] <;>
        by_cases h1 : 2 ^ u ≤ a <;> by_cases h2 : b ≤ 2 ^ u <;>
        first
        | exact ⟨a, b - 2 ^ u, .inl fun p => by have := v511997 p; omega⟩
        | exact ⟨a, b - 2 ^ u, .inr fun p => by have := v511997 p; omega⟩
        | exact ⟨a - 2 ^ u, b - 2 ^ u, .inl fun p => by have := v511997 p; omega⟩
        | exact ⟨a - 2 ^ u, b - 2 ^ u, .inr fun p => by have := v511997 p; omega⟩
        | exact ⟨a, b, .inl fun p => by have := v511997 p; omega⟩
        | exact ⟨a, b, .inr fun p => by have := v511997 p; omega⟩
        | exact ⟨b - 2 ^ u, a, .inl fun p => by have := v511997 p; omega⟩
        | exact ⟨b - 2 ^ u, a, .inr fun p => by have := v511997 p; omega⟩

lemma v510295.w668957 {it : v188849 u → α} (h : v510295 it) (t : α) : ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases hex : ∃ n p, val p = n ∧ t ≤ it p
  · refine ⟨Nat.find hex, fun p => ⟨fun hp => Nat.find_min' hex ⟨p, rfl, hp⟩, fun hp => ?_⟩⟩
    obtain ⟨p0, h0, ht⟩ := Nat.find_spec hex
    exact ht.trans (h p0 p (by omega))
  · refine ⟨2 ^ u, fun p => ⟨fun hp => (hex ⟨_, p, rfl, hp⟩).elim, fun hp => ?_⟩⟩
    have := v511997 p; omega

lemma w099859 (u) : ∀ it : v188849 u → α, v510295 (v872073 (v563531 u) it) := by
  induction u with
  | zero => intro it p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    simp only [v563531, w856995, v872073]
    refine v769418 (w593386 u) _ ?_ ?_ ?_ <;> simp only [w938564, w586911, w408985] <;> intro t <;>
      obtain ⟨a, ha⟩ := (ih fun p => it (v015092 0 p)).w668957 t <;>
      obtain ⟨b, hb⟩ := (ih fun p => it (v015092 1 p)).w668957 t <;>
      simp only [le_min_iff, le_max_iff, ha, hb]
    · exact ⟨a, 2 ^ u - b, .inl fun p => by have := v511997 p; omega⟩
    · exact ⟨2 ^ u - a, b, .inr fun p => by have := v511997 p; omega⟩
    · intro p q hpq
      have := v511997 p; have := v511997 q; omega

lemma w660711 (hk : Monotone key) (u) : ∀ it : v188849 u → α, v510295 it → v424760 key (w564904 u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => intro it _ _ p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it hs hp
    simp only [w564904, v424760] at hp
    obtain ⟨h1, hp⟩ := hp
    have hfix : w085452 (v015092 1 1, 0) it = it := by
      funext P
      induction P using w790632 with
      | h0 p =>
        rw [w938564, min_eq_left (hs _ _ ?_)]; rw [w331700, w117370]; have := v511997 p; omega
      | h1 p =>
        rw [w586911, max_eq_left (hs _ _ ?_)]; rw [w331700, w117370]; have := v511997 (p + 1); omega
    rw [hfix] at hp
    have hh (b : ZMod 2) := ih (fun p => it (v015092 b p))
      (fun p q h => hs _ _ (by simpa [val, v015092] using h)) (w130096 _ _ b hp)
    have cross p q (hk' : key (it (v015092 0 p)) = key (it (v015092 1 q))) : it (v015092 0 p) = it (v015092 1 q) := by
      have h0 := v511997 (0 : v188849 u); have := v511997 p
      rw [zero_add, v767216] at h0
      have w456038 := hk (hs (v015092 0 p) (v015092 0 1) (by rw [w331700, w331700]; omega))
      have w475049 := hk (hs (v015092 0 1) (v015092 1 0) (by rw [w331700, w117370]; omega))
      have w303567 := hk (hs (v015092 1 0) (v015092 1 q) (by rw [w117370, w117370, v767216]; omega))
      have w044747 := h1 (v015092 0 1)
      rw [w031918, zero_add, show (1 + 1 : v188849 u) = 0 from funext fun _ => w542374] at w044747
      rw [hh 0 p 1 (by order), w044747 (by order), hh 1 0 q (by order)]
    intro P Q hPQ
    induction P using w790632 <;> induction Q using w790632
    exacts [hh 0 _ _ hPQ, cross _ _ hPQ, (cross _ _ hPQ.symm).symm, hh 1 _ _ hPQ]

private lemma w248910 (u) : (∀ l ∈ v908000 u, l.1 l.2 = 1) ∧ ∀ l ∈ v563531 u, l.1 l.2 = 1 := by
  induction u <;> simp only [v908000, v563531, lift, List.forall_mem_map, List.forall_mem_cons,
    List.forall_mem_append, v015092, Fin.cons_succ, Fin.cons_zero] at * <;> simp_all

theorem w178139 : w933934.w331293 := by
  have hm : ∀ u, (v908000 u).length = u ∧ (w564904 u).length = u := fun u => by
    induction u <;> simp_all [v908000, w564904, lift]
  have hs : ∀ u, (v563531 u).length ≤ u ^ 2 := fun u => by
    induction u <;> simp_all [v563531, lift]; nlinarith
  intro u
  refine ⟨v563531 u ++ w564904 u, by simp [hm]; nlinarith [hs u], ?_⟩
  intro α β _ _ key hk it
  constructor
  · intro hp p q hpq
    have hinj := w660711 hk u _ (w099859 u it) (w388253 _ _ _ hp)
    obtain ⟨p', hp'⟩ := w408806 _ (w248910 u).2 it p
    obtain ⟨q', hq'⟩ := w408806 _ (w248910 u).2 it q
    rw [hp', hq'] at hpq ⊢; exact hinj _ _ hpq
  · intro h
    suffices ∀ (L : w359194 u) (it : v188849 u → α), (∀ p q, key (it p) = key (it q) → it p = it q) →
        v424760 key L it from this _ _ h
    intro L
    induction L with
    | nil => intros; trivial
    | cons l L ih =>
      intro it h
      refine And.intro (fun p => h _ _) (ih _ fun p q => ?_)
      obtain ⟨p', hp⟩ := w215911 l it p
      obtain ⟨q', hq⟩ := w215911 l it q
      rw [hp, hq]; exact h _ _

end w552359.w105355
