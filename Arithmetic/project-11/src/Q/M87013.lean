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
lemma w031918 (a b) (p q : v188849 u) : v015092 a p + v015092 b q = v015092 (a + b) (p + q) := by
  ext i; cases i using Fin.cases <;> rfl
lemma w790632 {P : v188849 (u + 1) → Prop} (h0 : ∀ p, P (v015092 0 p)) (h1 : ∀ p, P (v015092 1 p)) (p) : P p := by
  have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [← Fin.cons_self_tail p]
  rcases this (p 0) with e | e <;> rw [e]; exacts [h0 _, h1 _]
lemma w331700 (p : v188849 u) : val (v015092 0 p) = val p := by simp [val, v015092]
lemma w117370 (p : v188849 u) : val (v015092 1 p) = 2 ^ u + val p := by simp [val, v015092, ZMod.val_one]
lemma w542374 : (1 + 1 : ZMod 2) = 0 := by decide
lemma v511997 (p : v188849 u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have e : (1 : v188849 (u + 1)) = v015092 1 1 := by ext i; cases i using Fin.cases <;> rfl
    induction p using w790632 <;> simp only [e, w031918, w542374, zero_add, w331700, w117370, pow_succ] <;>
      grind
lemma v767216 : val (0 : v188849 u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => simp only [val, Pi.zero_apply, ZMod.val_zero, zero_mul, zero_add]; exact ih

noncomputable def v872073 : w359194 u → (v188849 u → α) → v188849 u → α
  | [], it => it
  | l :: L, it => v872073 L (w085452 l it)
lemma w856995 (L L' : w359194 u) (it : v188849 u → α) : v872073 (L ++ L') it = v872073 L' (v872073 L it) := by
  induction L generalizing it <;> simp [v872073, *]
lemma w388253 (L L' : w359194 u) (it : v188849 u → α) (h : v424760 key (L ++ L') it) :
    v424760 key L' (v872073 L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
lemma w978155 (l : v188849 u × Fin u) (it : v188849 (u + 1) → α) (b) :
    (fun p => w085452 (v015092 0 l.1, l.2.succ) it (v015092 b p)) = w085452 l fun p => it (v015092 b p) := by
  ext p; simp only [w085452, w031918, add_zero]; rfl
lemma w408985 (L : w359194 u) (it : v188849 (u + 1) → α) (b p) :
    v872073 (lift L) it (v015092 b p) = v872073 L (fun p => it (v015092 b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => rw [v872073, ← w978155]; exact ih _
lemma w130096 (L : w359194 u) (it : v188849 (u + 1) → α) (b) (h : v424760 key (lift L) it) :
    v424760 key L fun p => it (v015092 b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    exact ⟨fun p => by simpa only [w031918, add_zero] using h.1 (v015092 b p), w978155 l it b ▸ ih _ h.2⟩
lemma w938564 (x p : v188849 u) (it : v188849 (u + 1) → α) :
    w085452 (v015092 1 x, 0) it (v015092 0 p) = min (it (v015092 0 p)) (it (v015092 1 (p + x))) := by
  simp only [w085452, w031918, zero_add]; exact if_pos rfl
lemma w586911 (x p : v188849 u) (it : v188849 (u + 1) → α) :
    w085452 (v015092 1 x, 0) it (v015092 1 p) = max (it (v015092 1 p)) (it (v015092 0 (p + x))) := by
  simp only [w085452, w031918, w542374]; exact if_neg (one_ne_zero (α := ZMod 2))

lemma w215911 (l) (it : v188849 u → α) (p) : ∃ q, w085452 l it p = it q := by
  unfold w085452; split_ifs
  exacts [(min_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩), (max_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩)]
lemma w398905 (L : w359194 u) (it : v188849 u → α) (p) : ∃ q, v872073 L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih => obtain ⟨q, e⟩ := ih (w085452 l it); exact (w215911 l it q).imp fun _ => e.trans
lemma w408806 (L : w359194 u) (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : v188849 u → α) (p) :
    ∃ q, it p = v872073 L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, e⟩ : ∃ q, it p = w085452 l it q := by
      have e : p + l.1 + l.1 = p := by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
      have : ∀ a : ZMod 2, a + 1 = 0 ↔ ¬ a = 0 := by decide
      by_contra hc
      have h1 := not_exists.1 hc p; have h2 := not_exists.1 hc (p + l.1)
      simp only [w085452, e, Pi.add_apply, hL l (by simp), this] at h1 h2
      grind
    exact e ▸ ih (fun l h => hL l (by simp [h])) _ q

def v510295 (it : v188849 u → α) : Prop := ∀ p q, val p ≤ val q → it p ≤ it q
def w656522 (it : v188849 u → α) : Prop := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)

lemma v769418 {L : w359194 u} (ih : ∀ it : v188849 u → α, w656522 it → v510295 (v872073 L it)) (it : v188849 (u + 1) → α)
    (h0 : w656522 fun p => it (v015092 0 p)) (h1 : w656522 fun p => it (v015092 1 p))
    (h : ∀ t p q, t ≤ it (v015092 0 p) → t ≤ it (v015092 1 q)) : v510295 (v872073 (lift L) it) := by
  intro p q
  induction p using w790632 with
  | h0 p =>
    induction q using w790632 with
    | h0 q => simpa only [w331700, w408985] using ih _ h0 p q
    | h1 q =>
      obtain ⟨_, e⟩ := w398905 L (fun p => it (v015092 0 p)) p
      obtain ⟨_, e'⟩ := w398905 L (fun p => it (v015092 1 p)) q
      rw [w408985, w408985, e, e']; exact fun _ => h _ _ _ le_rfl
  | h1 p =>
    induction q using w790632 with
    | h0 q => rw [w331700, w117370]; have := v511997 q; omega
    | h1 q => simpa only [w117370, w408985, add_le_add_iff_left] using ih _ h1 p q

lemma w593386 (u) : ∀ it : v188849 u → α, w656522 it → v510295 (v872073 (v908000 u) it) := by
  induction u with
  | zero => exact fun it _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it h
    have key : ∀ a b, ∃ a' b', (∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        a' ≤ v ∧ v < b') ∨ ∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        ¬ (a' ≤ v ∧ v < b') := fun a b => by
      by_cases 2 ^ u ≤ a
      · exact ⟨a - 2 ^ u, b - 2 ^ u, Or.inl (by omega)⟩
      by_cases b ≤ 2 ^ u
      · exact ⟨a, b, Or.inl (by omega)⟩
      · exact ⟨b - 2 ^ u, a, Or.inr (by omega)⟩
    have lt : ∀ p : v188849 u, val p < 2 ^ u := fun p => by have := v511997 p; omega
    refine v769418 ih _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, b, H | H⟩ := h t <;>
      simp only [w938564, w586911, add_zero, le_min_iff, le_max_iff, H, w331700, w117370]
    · exact ⟨a, b - 2 ^ u, Or.inl fun p => by have := lt p; omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.symm.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · exact ⟨a, b - 2 ^ u, Or.inr fun p => by have := lt p; omega⟩
    all_goals have := lt p; have := lt q; omega

lemma v510295.w668957 {it : v188849 u → α} (h : v510295 it) (t : α) : ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases e : ∃ n p, val p = n ∧ t ≤ it p
  · obtain ⟨q, e1, e2⟩ := Nat.find_spec e
    exact ⟨_, fun p => ⟨fun h => Nat.find_min' e ⟨p, rfl, h⟩, fun H => e2.trans (h _ _ (e1 ▸ H))⟩⟩
  · exact ⟨2 ^ u, fun p => iff_of_false (fun h => e ⟨_, p, rfl, h⟩) (by have := v511997 p; omega)⟩

lemma w099859 (u) : ∀ it : v188849 u → α, v510295 (v872073 (v563531 u) it) := by
  induction u with
  | zero => exact fun it p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    rw [v563531, w856995]
    refine v769418 (w593386 u) _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, A⟩ := (ih fun p => it (v015092 0 p)).w668957 t <;>
      obtain ⟨b, B⟩ := (ih fun p => it (v015092 1 p)).w668957 t <;>
      simp only [w938564, w586911, le_min_iff, le_max_iff, w408985, A, B]
    · exact ⟨a, 2 ^ u - b, Or.inl fun p => by have := v511997 p; omega⟩
    · exact ⟨2 ^ u - a, b, Or.inr fun p => by have := v511997 p; omega⟩
    · have := v511997 p; have := v511997 q; omega

lemma w660711 (hk : Monotone key) (u) : ∀ it : v188849 u → α, v510295 it → v424760 key (w564904 u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => exact fun it _ _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    rintro it h ⟨h1, h2⟩
    have le : ∀ p q, it (v015092 0 p) ≤ it (v015092 1 q) := fun p q => h _ _ (by
      rw [w331700, w117370]; have := v511997 p; omega)
    rw [show w085452 (v015092 1 1, 0) it = it from funext (w790632 (fun p => by rw [w938564, min_eq_left (le ..)])
      fun p => by rw [w586911, max_eq_left (le ..)])] at h2
    have w586492 := ih _ (fun p q e => h _ _ (by rwa [w331700, w331700])) (w130096 _ _ 0 h2)
    have g1 := ih _ (fun p q e => h _ _ (by rw [w117370, w117370]; omega)) (w130096 _ _ 1 h2)
    have cr : ∀ p q, key (it (v015092 0 p)) = key (it (v015092 1 q)) → it (v015092 0 p) = it (v015092 1 q) :=
      fun p q e => by
        have a := hk (h (v015092 0 p) (v015092 0 (0 + 1)) (by
          rw [w331700, w331700]; have := v511997 p; have := v511997 (0 : v188849 u); rw [v767216] at this
          omega))
        have b := hk (le (0 + 1) 0)
        have c := hk (h (v015092 1 0) (v015092 1 q) (by rw [w117370, w117370, v767216]; omega))
        have d := h1 (v015092 1 0)
        simp only [w031918, w542374] at d
        exact (w586492 _ _ (by order)).trans ((d (by order)).symm.trans (g1 _ _ (by order)))
    exact w790632 (fun p => w790632 (w586492 p) (cr p)) fun p =>
      w790632 (fun q e => (cr q p e.symm).symm) (g1 p)

theorem w178139 : w933934.w331293 := by
  intro u
  have lm : ∀ u, (v908000 u).length = u := fun u => by induction u <;> simp [v908000, lift, *]
  have w384715 : ∀ u, (w564904 u).length = u := fun u => by induction u <;> simp [w564904, lift, *]
  have w222901 : ∀ u, (v563531 u).length ≤ u ^ 2 := fun u => by
    induction u <;> simp [v563531, lift, lm]; nlinarith
  have w161593 : ∀ {u} {L : w359194 u}, (∀ l ∈ L, l.1 l.2 = 1) → ∀ l ∈ lift L, l.1 l.2 = 1 := fun h l hl => by
    obtain ⟨l, h2, rfl⟩ := List.mem_map.1 hl; exact h l h2
  have w951490 : ∀ u, ∀ l ∈ v908000 u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [v908000]
    | succ u ih => exact List.forall_mem_cons.2 ⟨rfl, w161593 ih⟩
  have w356495 : ∀ u, ∀ l ∈ v563531 u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [v563531]
    | succ u ih => exact List.forall_mem_append.2 ⟨w161593 ih, List.forall_mem_cons.2 ⟨rfl, w161593 (w951490 u)⟩⟩
  refine ⟨v563531 u ++ w564904 u, by rw [List.length_append, w384715]; nlinarith [w222901 u],
    fun α β _ _ key hk it => ⟨fun h p q => ?_, ?_⟩⟩
  · obtain ⟨p, e⟩ := w408806 _ (w356495 u) it p; obtain ⟨q, e'⟩ := w408806 _ (w356495 u) it q
    rw [e, e']; exact w660711 hk u _ (w099859 u it) (w388253 _ _ _ h) p q
  · induction v563531 u ++ w564904 u generalizing it with
    | nil => exact fun _ => trivial
    | cons l L ih =>
      refine fun h => ⟨fun p => h _ _, ih _ fun p q => ?_⟩
      obtain ⟨p, e⟩ := w215911 l it p; obtain ⟨q, e'⟩ := w215911 l it q
      rw [e, e']; exact h p q

end w552359.w105355
