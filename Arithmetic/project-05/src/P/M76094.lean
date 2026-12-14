module

public import P.M56743

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι κ : Type} {s s' : ℕ}

lemma w638728 {K : Type} [Fintype K] {g : (ι → F) → K → F} (hg : ∀ k, w843220 (g · k)) (Φ : (K → F) → w654877)
    (hΦ : ∀ x, w849728 (Φ x) := by w356400) : w516496 (8 * 2 ^ card K) fun x => Φ (g x) := (w322075 K Φ hΦ).comp hg
lemma w174327 {K : Type} [Fintype K] {f g : (ι → F) → K → F} (hf : ∀ k, w843220 (f · k)) (hg : ∀ k, w843220 (g · k)) :
    w516496 (card K) fun x => v777704 (f x = g x) :=
  (w624417 fun k => w722664 (hf k) (hg k) (hf k) fun a b _ => a = b).mono (by simp) fun x => by
    simp only [funext_iff]
lemma w971025 {n} (c : Fin (n + 1) → F) : w733006 c = (c 0).val + 2 * w733006 fun i => c i.succ := by
  simp only [w410035, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
  congr 1; exact sum_congr rfl fun i _ => by ring
lemma w348184 {n k} {a : Fin n → F} (h : w733006 a = k) : a = w687516 n k :=
  w323031 (by rw [w042790 (h ▸ w513146 a), h])

lemma w336400 (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F},
    (∀ i, w843220 (a · i)) → (∀ i, w843220 (b · i)) → (∀ i, w843220 (c · i)) → w843220 ci →
    w516496 (257 * n + 1) fun x => v777704 (w733006 (c x) = w733006 (a x) + w733006 (b x) + (ci x).val) := by
  induction n with
  | zero => exact fun _ _ _ hi => w987486 (w722664 hi hi hi fun o _ _ => 0 = o.val) fun x => by simp [w410035]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : w843220 fun x : ι ⊕ Unit → F => x (.inr ()) := w843220.v910903 _
    refine w550935 (w243959 (w782360 (w638728 (K := Fin 5) (g := fun x => ![a (fun j => x (.inl j)) 0,
      b (fun j => x (.inl j)) 0, c (fun j => x (.inl j)) 0, ci fun j => x (.inl j), x (.inr ())]) (fun k => by
        fin_cases k
        exacts [(ha 0).w876644 Sum.inl, (hb 0).w876644 Sum.inl, (hc 0).w876644 Sum.inl, hi.w876644 Sum.inl, v])
      fun w => v777704 ((w 2).val + 2 * (w 4).val = (w 0).val + (w 1).val + (w 3).val))
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (c := fun x i => c (fun j => x (.inl j)) i.succ) (fun i => (ha _).w876644 Sum.inl)
        (fun i => (hb _).w876644 Sum.inl) (fun i => (hc _).w876644 Sum.inl) v))
      (fun x _ => a x 0 * b x 0 + a x 0 * ci x + b x 0 * ci x) fun x u => ?_) (by simp; omega)
    simp only [Sum.elim_inl, Sum.elim_inr, w971025 (a x), w971025 (b x), w971025 (c x), funext_iff,
      Unique.forall_iff]
    simp
    generalize (w733006 fun i => a x i.succ) = A, (w733006 fun i => b x i.succ) = B, (w733006 fun i => c x i.succ) = C,
      a x 0 = p, b x 0 = q, ci x = i, u () = y, c x 0 = z
    have k : ∀ p q i y : F, y = p * q + p * i + q * i ↔ y.val = (p.val + q.val + i.val) / 2 := by decide
    have := ZMod.val_lt z
    rw [k]; omega

lemma w051190 [Nonempty ι] {J : Type} [Fintype J] {w} {a : (ι → F) → J → Fin w → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, w843220 (a · j i)) (ho : ∀ i, w843220 (o · i)) :
    w516496 (300 * (card J + 1) * (w + 1)) fun x => v777704 (w733006 (o x) = ∑ j, w733006 (a x j)) := by
  have key : ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin w → F) (o : (ι → F) → Fin w → F),
      (∀ j i, w843220 (a · j i)) → (∀ i, w843220 (o · i)) →
      w516496 (300 * (#S + 1) * (w + 1)) fun x => v777704 (w733006 (o x) = ∑ j ∈ S, w733006 (a x j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact fun ι _ a o ha ho => (w336400 w ho ho ho (w843220.const 0)).mono (by simp; omega) fun x =>
        w279204 (by simp)
    | insert j S hj ih =>
      intro ι _ a o ha ho
      refine w550935 (w243959 (w782360 (ih (ι ⊕ Fin w) (fun x => a fun i => x (.inl i)) (fun x i => x (.inr i))
        (fun j i => (ha j i).w876644 Sum.inl) fun i => w843220.v910903 _) (w336400 w (fun i => (ha j i).w876644 Sum.inl)
        (fun i => w843220.v910903 (.inr i)) (fun i => (ho i).w876644 Sum.inl) (w843220.const 0)))
        (fun x => w687516 w (∑ j ∈ S, w733006 (a x j))) fun x u => ?_) (by simp [hj]; nlinarith)
      simp only [Sum.elim_inl, Sum.elim_inr, sum_insert hj, ZMod.val_zero, add_zero]
      refine ⟨fun h => ⟨w348184 h.1, by rw [h.2, h.1]⟩, fun h => ?_⟩
      have := w513146 (o x)
      have e : w733006 u = _ := h.1 ▸ w042790 (by omega)
      exact ⟨e, by rw [h.2, ← e]⟩
  exact key univ ι a o ha ho

def v758983 {n} (w : ℕ) (a : Fin n → F) (i : Fin w) : F := if h : i < n then a ⟨i, h⟩ else 0
lemma w885416 {n w} (h : n ≤ w) (a : Fin n → F) : w733006 (v758983 w a) = w733006 a := by
  rw [w410035, w410035, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range,
    ← sum_subset (range_mono h) fun i _ hi => by simp at hi; simp [v758983, hi.not_gt]]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  simp [v758983, this, this.trans_le h]
lemma w082951 [Nonempty ι] {n w} {a : (ι → F) → Fin n → F} (h : ∀ i, w843220 (a · i)) (i) :
    w843220 fun x => v758983 w (a x) i := w843220.v740925 (fun _ => h _) fun _ => w843220.const _

lemma w505707 {G : Type} [Fintype G] {w} {v : (ι → F) → G → ℕ} (w573381 : ∀ x g, v x g < 2 ^ w)
    {p : (ι → F) → (G → ℕ) → Prop}
    (h : w516496 s fun x : ι ⊕ G × Fin w → F => v777704 (∀ g, w733006 (fun i => x (.inr (g, i))) = v (fun i => x (.inl i)) g))
    (h' : w516496 s' fun x : ι ⊕ G × Fin w → F => v777704 (p (fun i => x (.inl i)) fun g => w733006 fun i => x (.inr (g, i)))) :
    w516496 (card G * w + (s + s')) fun x => v777704 (p x (v x)) := by
  refine w550935 (w243959 (w782360 h h') (fun x k => w687516 w (v x k.1) k.2) fun x u => ?_) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨funext fun k => congrFun (w348184 (h.1 k.1)) k.2, by simpa only [h.1] using h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  simpa only [w042790 (w573381 ..), implies_true, true_and] using h

lemma w807754 [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] {σ : ℕ}
    (h : card J + 2 ^ card K1 ≤ 2 ^ σ) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    {g : (ι → F) → (K1 → F) → K2 → F} (ha : ∀ j k, w843220 (a · j k)) (ho : ∀ j k, w843220 (o · j k))
    (hg : ∀ j k, w843220 (g · j k)) : w516496 (1000 * (card J + 2 ^ card K1) * (card K1 + card K2 + 1) * (σ + 1) ^ 2)
      fun x => v777704 (∀ j, o x j = g x (a x j)) := by
  refine (w909573 ι (J ⊕ (K1 → F)) K1 K2 σ (fun x => Sum.elim (a x) id) (fun x => Sum.elim (o x) (g x))
    (by simpa) (by rintro (j | j) k; exacts [ha _ _, w843220.const _])
    (by rintro (j | j) k; exacts [ho _ _, hg _ _])).mono (by simp) fun x => w279204
    ⟨fun H j => H (.inl j) (.inr _) rfl, fun H => ?_⟩
  rintro (j | j) (j' | j') e <;> simp at e ⊢ <;> simp [H, e]

lemma w915655 {ι J : Type} [Fintype J] {w n : ℕ} {act : (ι → F) → J → F} (ha : ∀ j, w843220 (act · j))
    (w513829 : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    w516496 (20 * (card J + 1) * (w + 1)) fun x => v777704 (w130284 (act x · = 1) (card J) ≤ n) := by
  have v : ∀ t, w843220 fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => w843220.v910903 _
  have hc : ∀ (p : J → Prop) t, w733006 (w687516 (w + 1) (w130284 p t)) = w130284 p t := fun p t =>
    w042790 ((card_le_univ _).trans_lt w513829)
  refine w550935 (w243959 (w782360 (w646692 (fun j => (ha j).w876644 Sum.inl) fun t k => v (t, k))
    (v810778.w285766.w452360 (w + 1) (fun k => v (.last _, k)) (fun k => w843220.const (w687516 (w + 1) n k))
      (w843220.const 1) (w843220.const 1))) (fun x p => w687516 (w + 1) (w130284 (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, true_iff, w042790 hn, ← le_iff_lt_or_eq]
  refine ⟨fun h => ⟨funext fun p => congrFun (w323031 ((h.1 p.1).trans (hc _ _).symm)) p.2,
    (h.1 (.last _)).ge.trans h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc (act x · = 1) t, (hc (act x · = 1) _).le.trans h⟩

lemma w817915 {ι : Type} {a b c e : (ι → F) → F} (ha : w843220 a) (hb : w843220 b) (hc : w843220 c) (he : w843220 e)
    (p : F → F → F → F → Prop) : w516496 128 fun x => v777704 (p (a x) (b x) (c x) (e x)) :=
  w638728 (K := Bool × Bool) (g := fun x k => cond k.1 (cond k.2 (a x) (b x)) (cond k.2 (c x) (e x)))
    (by rintro ⟨_ | _, _ | _⟩ <;> assumption) fun u => v777704 (p (u (true, true)) (u (true, false)) (u (false, true))
      (u (false, false)))
section
variable {J : Type} [Fintype J] {S : J → Prop} {v v' : J → F}
lemma w567012 (h : ∀ j, S j → v j = v' j) : v844889 S v = v844889 S v' := funext fun i => by
  unfold v844889; split_ifs with q
  exacts [h _ q.choose_spec.1, rfl]
lemma w268846 {K : Type} (v : J → K → F) (i k) : v844889 S v i k = v844889 S (v · k) i := by
  unfold v844889; split_ifs <;> rfl
lemma w831236 {p : Prop} : (v777704 p : F) = 1 ↔ p := by by_cases p <;> simp [*]
end
lemma w286000 {α β : Type} (s : α ↪ β) (f g : α → F) : (∀ b, Function.extend s f 0 b = Function.extend s g 0 b) ↔
    ∀ a, f a = g a := by rw [← funext_iff, (Function.extend_injective s.injective 0).eq_iff, funext_iff]
lemma w046022 {α β ι : Type} [Nonempty ι] (s : α → β) (r : α → ι) (b) :
    w843220 fun x : ι → F => Function.extend s (fun a => x (r a)) 0 b := w843220.v740925 (fun _ => .v910903 _) fun _ => .const _

lemma w604805 {D : Type} {Φ : (D ⊕ ι → F) → w654877} (h : w516496 s Φ) (d : D → F) :
    w516496 (s + 2) fun x => Φ (Sum.elim d x) := by
  have z : w843220 fun x : ι ⊕ Unit → F => x (.inr ()) := w843220.v910903 _
  refine w987486 (w550935 (w481191 ((w722664 z z z fun a _ _ => a = 0).mul (h.comp
    (g := fun x => Sum.elim d fun i => x (.inl i)) ?_))) (by simp; omega)) fun x => ?_
  · rintro (i | i); exacts [w843220.const _, w843220.v910903 _]
  · simpa [funext_iff, Unique.forall_iff] using (w967944 (0 : Unit → F) fun _ => Φ (Sum.elim d x)).symm

lemma w465553 (κ a : ℕ) : ∃ b₀, ∀ b ≥ b₀, (κ * b + 2) ^ a ≤ 2 ^ b := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt (2 * a) (r := 2) one_lt_two).eventually_lt_const one_pos
  obtain ⟨b₀, h⟩ := Filter.eventually_atTop.1 this
  refine ⟨b₀ + κ + 2, fun b hb => ?_⟩
  have := (div_lt_one (by positivity)).1 (h b (by omega))
  refine le_trans ?_ (by exact_mod_cast this.le : b ^ (2 * a) ≤ 2 ^ b)
  rw [pow_mul]; gcongr; nlinarith [(by omega : κ + 2 ≤ b)]

lemma w242364 {Φ Ψ : (ι → F) → w654877} {b : (ι → F) → F} (hb : w843220 b) (h : w516496 s Φ) (h' : w516496 s' Ψ) :
    w516496 (10 * s + 10 * s') fun x => if b x = 1 then Φ x else Ψ x :=
  w987486 ((w528417 _ _ _ _ hb h).mul (w528417 _ _ _ _ (hb.map fun a => v777704 (a ≠ 1)) h')) fun x => by
    by_cases q : b x = 1 <;> simp [q]

lemma w591477 (c : Prop) {_ : Decidable c} (p q : Prop) :
    (if c then v777704 p else v777704 q : w654877) = v777704 ((c → p) ∧ (¬ c → q)) := by by_cases c <;> simp [*]
lemma w874353 {A : ℕ} {Φ : (ι → F) → w654877} (h : w153461 A Φ) (hΦ : ∀ x, w849728 (Φ x) := by w356400) :
    w516496 (8 * 2 ^ A) Φ := by
  obtain ⟨s, a, b⟩ := h
  exact w550935 (w987486 (w638728 (K := s) (fun k => .v910903 k.1)
    (fun u => Φ fun i => if h : i ∈ s then u ⟨i, h⟩ else 0) fun _ => hΦ _)
    fun x => b _ _ fun i h => by simp [h]) (by simp; gcongr)
lemma w585228 {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → w654877) :
    ∑ y, v777704 (∀ p, (¬ ∃ a, e a = p) → y p = 0) * H y = ∑ y, H (Function.extend e y 0) :=
  (Fintype.sum_of_injective _ (Function.extend_injective e.injective 0) _ _ (fun y h => by
    rw [w689352 fun z => h ⟨y ∘ e, funext fun p => ?_⟩, zero_mul]
    by_cases q : ∃ a, e a = p
    exacts [by obtain ⟨a, rfl⟩ := q; exact e.injective.extend_apply .., (Function.extend_apply' _ _ _ q).trans (z p q).symm])
    fun y => by rw [w077934, if_pos, one_mul]; exact fun p q => Function.extend_apply' _ _ _ q).symm

def wt {J : Type} [Fintype J] (a : J → F) : ℕ := #{j | a j = 1}
def w553964 (w : ℕ) : ℕ := (Nat.log 2 w + 1) ^ 3
lemma w995779 {J J' : Type} [Fintype J] [Fintype J'] (f : (J ⊕ J' → F) → w654877) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := w968454 f
lemma w506225 (a : F) : a = 0 ∨ a = 1 := by revert a; decide

end
end w357961.v810778
