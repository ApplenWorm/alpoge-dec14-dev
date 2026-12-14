module

public import P.M88508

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
variable {ι : Type} {s b T : ℕ}

def w630736 (s b : ℕ) : ℕ := 24000 * (s + 2 ^ b) * (b + 1) ^ 3

lemma w951764 (J : Type) [Fintype J] {m : ℕ} (hm : 0 < m) :
    ∃ (n : ℕ) (grp : J → Fin n), n * m ≤ card J + m ∧ ∀ i, card {j // grp j = i} ≤ m := by
  have hn : card J ≤ (card J / m + 1) * m := by
    rw [mul_comm]; exact (Nat.lt_mul_div_succ _ hm).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin (card J / m + 1) × Fin m) (by simpa)
  refine ⟨_, fun j => (e j).1, ?_, fun i => ?_⟩
  · have := Nat.div_mul_le_self (card J) m
    rw [add_mul, one_mul]; omega
  · have inj : Function.Injective fun j : {j // (e j).1 = i} => (e j.1).2 := fun j j' h =>
      Subtype.ext (e.injective (Prod.ext (j.2.trans j'.2.symm) h))
    simpa using Fintype.card_le_of_injective _ inj

lemma w111536 [Val] [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] (w513829 : card J ≤ s)
    (h1 : card K1 = b) (h2 : card K2 = b + 2) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    (G : (K1 → F) → K2 → F) (ha : ∀ j k, w843220 (a · j k)) (ho : ∀ j k, w843220 (o · j k)) :
    w516496 (w630736 s b) fun x => v777704 (∀ j, o x j = G (a x j)) := by
  obtain ⟨n, grp, hn, hg⟩ := w951764 J (m := 2 ^ b) (by positivity)
  have one : ∀ i : Fin n, w516496 (24000 * 2 ^ b * (b + 1) ^ 3) fun x =>
      v777704 (∀ j : {j // grp j = i}, o x j.1 = G (a x j.1)) := fun i => by
    have hi := hg i
    refine w550935 (w807754 (J := {j // grp j = i}) (σ := b + 1) (g := fun _ => G)
      (a := fun x j => a x j.1) (o := fun x j => o x j.1)
      (by rw [h1, pow_succ]; omega) (fun j => ha j.1) (fun j => ho j.1) fun _ _ => w843220.const _) ?_
    rw [h1, h2]
    calc _ ≤ 1000 * (2 * 2 ^ b) * (3 * (b + 1)) * (2 * (b + 1)) ^ 2 := by gcongr <;> omega
      _ = _ := by ring
  refine (w624417 one).mono ?_ fun x => w279204 ⟨fun H j => H _ ⟨j, rfl⟩, fun H _ j => H j.1⟩
  rw [Fintype.card_fin, w630736]
  calc _ = 24000 * (n * 2 ^ b) * (b + 1) ^ 3 := by ring
    _ ≤ _ := by gcongr; omega

structure Val.w163708 (W V : Val) {K : Type} (dec : (K → F) → SignType × ℤ) (enc : SignType × ℤ → K → F) : Prop where
  w994966 : ∀ t, W.v753664 (V.var t) dec
  w321670 : ∀ t v, dec (enc (V.φ t v)) = V.φ t v

section
variable {V W : Val} {K N : Type} {dec : (K → F) → SignType × ℤ} {enc : SignType × ℤ → K → F}

def w501894 (nm : V.w229600 → N → F) (f : @w107230 V) (v : @w574571 V → F) : N ⊕ Fin V.a → F :=
  f.elim (fun _ => 0) fun c => Sum.elim (nm c.1) fun k => c.2.2 k (v (.inr k))

def w427070 [Nonempty V.w229600] (nm : V.w229600 → N → F) (enc : SignType × ℤ → K → F) (tag : N ⊕ Fin V.a → F) : K → F :=
  enc (V.φ (Function.invFun nm fun k => tag (.inl k)) fun k => tag (.inr k))

def w998883 (dec : (K → F) → SignType × ℤ) (f : @w107230 V) (v : @w574571 V → F) (o : K → F) : w654877 :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (dec o) else 1

lemma w581993 [Nonempty V.w229600] (h : W.w163708 V dec enc) {nm : V.w229600 → N → F} (hn : nm.Injective)
    (f : @w107230 V) (v : @w574571 V → F) : w998883 dec f v (w427070 nm enc (w501894 nm f v)) = @w107230.ev V f v := by
  rcases f with s | c
  · rfl
  · simp only [w998883, w427070, w501894, w107230.ev, Sum.elim_inr, Sum.elim_inl, h.w321670]
    rw [Function.leftInverse_invFun hn c.1]

lemma w459489 [Nonempty ι] (nm : V.w229600 → N → F) (f : @w107230 V) (arg : @w574571 V → ι) (k) :
    w843220 fun x : ι → F => w501894 nm f (fun t => x (arg t)) k := by
  rcases f with s | c
  · exact w843220.const _
  · rcases k with k | k
    exacts [w843220.const _, (w843220.v910903 _).map (c.2.2 k)]

lemma w475002 (h : W.w163708 V dec enc) (f : @w107230 V) (arg : @w574571 V → ι) (o : K → ι) :
    @w516496 W ι 10 fun x => w998883 dec f (fun t => x (arg t)) fun k => x (o k) := by
  have : Nonempty ι := ⟨arg (.inl 0)⟩
  rcases f with s | c
  · refine (w516496.val (w843220.v910903 (arg (.inl 0))) (w843220.v910903 (arg (.inl 1))) (w843220.v910903 (arg (.inl 2)))
      fun p q r => (s ![p, q, r] : SignType)).mono (by omega) fun x => ?_
    simp only [w998883, Sum.elim_inl]
    congr 2; funext t; fin_cases t <;> rfl
  · exact w528417 _ 1 _ _ ((w843220.v910903 (arg (.inl 0))).map c.2.1) (w516496.w939384 (h.w994966 c.1) fun k => w843220.v910903 (o k))

lemma w017639 [Fintype K] [Fintype N] [Nonempty V.w229600] (h : W.w163708 V dec enc) {nm : V.w229600 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {C : Type} [Fintype C] (hC : card C ≤ s)
    (arg : C → @w574571 V → ι) (rel : C → @w107230 V) :
    @w516496 W ι (s * (b + 12) + w630736 s b) fun x => ∏ c, @w107230.ev V (rel c) fun t => x (arg c t) := by
  rcases isEmpty_or_nonempty C with _ | ⟨⟨c₀⟩⟩
  · exact w987486 w051011 fun x => by simp
  have : Nonempty ι := ⟨arg c₀ (.inl 0)⟩
  have w497969 := @w111536 (ι ⊕ C × K) s b W _ C (N ⊕ Fin V.a) K _ _ _ hC (by simpa using h1) h2
    (fun x c => w501894 nm (rel c) fun t => x (.inl (arg c t))) (fun x c k => x (.inr (c, k))) (w427070 nm enc)
    (fun c => w459489 (ι := ι ⊕ C × K) nm (rel c) fun t => .inl (arg c t)) fun _ _ => w843220.v910903 _
  have read := w613196 fun c => w475002 (ι := ι ⊕ C × K) h (rel c) (fun t => .inl (arg c t)) fun k => .inr (c, k)
  refine (w481191 (w497969.mul read)).mono ?_ fun x => ?_
  · rw [Fintype.card_prod, h2]
    calc _ = card C * (b + 12) + w630736 s b := by ring
      _ ≤ _ := by gcongr
  · simp only [Sum.elim_inl, Sum.elim_inr]
    let code : C × K → F := fun p => w427070 nm enc (w501894 nm (rel p.1) fun t => x (arg p.1 t)) p.2
    have w615748 : ∀ u : C × K → F, (∀ c, (fun k => u (c, k)) =
        w427070 nm enc (w501894 nm (rel c) fun t => x (arg c t))) ↔ u = code := fun u => by
      simp only [funext_iff, Prod.forall, code]
    simp only [w615748]
    rw [w967944 code fun u => ∏ c, w998883 dec (rel c) (fun t => x (arg c t)) fun k => u (c, k)]
    exact prod_congr rfl fun c _ => w581993 h hn _ _

lemma w362316 [Fintype K] [Fintype N] [Nonempty V.w229600] (h : W.w163708 V dec enc) {nm : V.w229600 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {Θ : (v188849 T → ι → F) → w654877}
    (H : @w851932 V _ _ s Θ) : @w851932 W _ _ (s * (b + 13) + w630736 s b) Θ := by
  obtain ⟨A, C, _, _, arg, rel, hA, hC, e⟩ := H
  refine w322627 (w256543 (w599661 (w017639 h hn h1 h2 hC arg rel))) ?_ fun x => e x
  rw [show s * (b + 13) = s + s * (b + 12) by ring]; omega

lemma w731748 [Nonempty V.w229600] (h : card V.w229600 * 2 ^ V.a ≤ 2 ^ b) :
    V.a ≤ b ∧ ∃ nm : V.w229600 → Fin (b - V.a) → F, nm.Injective := by
  have hp : 0 < card V.w229600 := Fintype.card_pos
  have ha : V.a ≤ b := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ hp).trans h)
  have hc : card V.w229600 ≤ 2 ^ (b - V.a) := by
    refine Nat.le_of_mul_le_mul_right (h.trans_eq ?_) (by positivity : 0 < 2 ^ V.a)
    rw [← pow_add, Nat.sub_add_cancel ha]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := V.w229600) (β := Fin (b - V.a) → F) (by simpa using hc)
  exact ⟨ha, e, e.injective⟩

theorem w379299.w094047 [Fintype K] (h : W.w163708 V dec enc) (h1 : card V.w229600 * 2 ^ V.a ≤ 2 ^ b)
    (h2 : card K = b + 2) {α : ℕ} {I : Type} {Φ : I → (v188849 T → ι → F) → w654877} (H : @w379299 V _ _ _ s α Φ) :
    @w379299 W _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, e⟩ := H
  refine ⟨D, _, Θ, d, hD, ?_, e⟩
  have size : s * (b + 13) + w630736 s b ≤ 10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3 := by
    have hb : b + 1 ≤ (b + 1) ^ 3 := Nat.le_self_pow (by omega) _
    have : s * (b + 13) ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    rw [w630736]; nlinarith [Nat.zero_le ((s + 2 ^ b) * (b + 1) ^ 3)]
  rcases isEmpty_or_nonempty V.w229600 with hE | _
  · refine w322627 (w851932.lift' (V := V) (V' := W) (fun t => hE.elim t) hΘ) (le_trans ?_ size) fun _ => rfl
    nlinarith [Nat.zero_le (w630736 s b), Nat.zero_le (s * b)]
  · obtain ⟨ha, nm, hn⟩ := w731748 h1
    exact w322627 (w362316 h hn (by simp; omega) h2 hΘ) size fun _ => rfl
end

def w791094 (b D : ℕ) (p : SignType × ℤ) : Fin (b + 2) → F :=
  Fin.cons (if p.1 = 0 then 0 else 1) (Fin.cons (if p.1 = 1 then 0 else 1) (w687516 b (p.2 + D).toNat))

lemma w886373 {D : ℕ} (hD : 2 * D < 2 ^ b) {p : SignType × ℤ} (hp : |p.2| ≤ D) :
    ((if w791094 b D p 0 = 0 then 0 else if w791094 b D p 1 = 0 then 1 else -1 : SignType),
      (w733006 (fun k : Fin b => w791094 b D p k.succ.succ) : ℤ) - D) = p := by
  obtain ⟨σ, h⟩ := p
  have hh := abs_le.1 hp
  have e1 : w791094 b D (σ, h) 1 = if σ = 1 then 0 else 1 := rfl
  refine Prod.ext ?_ ?_
  · rw [e1]; rcases σ with _ | _ | _ <;> simp [w791094]
  · simp only [w791094, Fin.cons_succ]
    rw [w042790 (by simp only at hh; omega)]
    simp only at hh; omega

end
end w357961.v810778
