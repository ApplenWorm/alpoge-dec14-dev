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
  let e := Fintype.equivFin J
  refine ⟨card J / m + 1, fun j => ⟨(e j : ℕ) / m, Nat.lt_succ_of_le (Nat.div_le_div_right (e j).2.le)⟩,
    ?_, fun i => ?_⟩
  · rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine (Fintype.card_le_of_injective (fun j => (⟨(e j.1 : ℕ) % m, Nat.mod_lt _ hm⟩ : Fin m)) ?_).trans
    (Fintype.card_fin m).le
  rintro ⟨j, hj⟩ ⟨k, hk⟩ h
  have h1 : (e j : ℕ) / m = (e k : ℕ) / m := by simpa using congrArg Fin.val (hj.trans hk.symm)
  have h2 : (e j : ℕ) % m = (e k : ℕ) % m := by simpa using congrArg Fin.val h
  exact Subtype.ext (e.injective (Fin.ext (by
    rw [← Nat.div_add_mod (e j : ℕ) m, ← Nat.div_add_mod (e k : ℕ) m, h1, h2])))

lemma w111536 [Val] [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] (w513829 : card J ≤ s)
    (h1 : card K1 = b) (h2 : card K2 = b + 2) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    (G : (K1 → F) → K2 → F) (ha : ∀ j k, w843220 (a · j k)) (ho : ∀ j k, w843220 (o · j k)) :
    w516496 (w630736 s b) fun x => v777704 (∀ j, o x j = G (a x j)) := by
  obtain ⟨n, grp, hn, hg⟩ := w951764 J (m := 2 ^ b) (by positivity)
  have hi : ∀ i : Fin n, w516496 (1000 * 2 ^ (b + 1) * (b + (b + 2) + 1) * (b + 1 + 1) ^ 2)
      fun x => v777704 (∀ j : {j // grp j = i}, o x j = G (a x j)) := fun i => by
    have hσ : card {j // grp j = i} + 2 ^ card K1 ≤ 2 ^ (b + 1) := by
      rw [h1, pow_succ]; have := hg i; omega
    refine w550935 (w807754 hσ (a := fun x j => a x j) (o := fun x j => o x j) (g := fun _ => G)
      (fun j k => ha j k) (fun j k => ho j k)
      fun j k => ⟨Classical.arbitrary ι, fun _ => G j k, fun _ => rfl⟩) ?_
    rw [h1, h2]; gcongr; rw [pow_succ]; have := hg i; omega
  refine w516496.mono (w624417 hi) ?_ fun x => ?_
  · have e1 : n * 2 ^ (b + 1) ≤ 2 * (s + 2 ^ b) := by rw [pow_succ]; nlinarith
    have e2 : (b + (b + 2) + 1) * (b + 1 + 1) ^ 2 ≤ 12 * (b + 1) ^ 3 := by
      nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 2), Nat.zero_le b]
    calc Fintype.card (Fin n) * (1000 * 2 ^ (b + 1) * (b + (b + 2) + 1) * (b + 1 + 1) ^ 2)
        = 1000 * (n * 2 ^ (b + 1)) * ((b + (b + 2) + 1) * (b + 1 + 1) ^ 2) := by
          rw [Fintype.card_fin]; ring
      _ ≤ 1000 * (2 * (s + 2 ^ b)) * (12 * (b + 1) ^ 3) := by gcongr
      _ = w630736 s b := by unfold w630736; ring
  · congr 1; exact propext ⟨fun h j => h _ ⟨j, rfl⟩, fun h i j => h j⟩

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
  · simp only [w998883, w427070, w501894, w107230.ev, Sum.elim_inr, Sum.elim_inl]
    rw [Function.leftInverse_invFun hn c.1, h.w321670]

lemma w459489 [Nonempty ι] (nm : V.w229600 → N → F) (f : @w107230 V) (arg : @w574571 V → ι) (k) :
    w843220 fun x : ι → F => w501894 nm f (fun t => x (arg t)) k := by
  rcases f with s | c
  · exact ⟨Classical.arbitrary ι, fun _ => 0, fun _ => rfl⟩
  rcases k with n | k
  · exact ⟨Classical.arbitrary ι, fun _ => nm c.1 n, fun _ => rfl⟩
  · exact ⟨arg (.inr k), c.2.2 k, fun _ => rfl⟩

lemma w475002 (h : W.w163708 V dec enc) (f : @w107230 V) (arg : @w574571 V → ι) (o : K → ι) :
    @w516496 W ι 10 fun x => w998883 dec f (fun t => x (arg t)) fun k => x (o k) := by
  let _ : Val := W
  have : Nonempty ι := ⟨arg (.inl 0)⟩
  have hl : ∀ t, w843220 fun x : ι → F => x (arg t) := fun t => ⟨arg t, id, fun _ => rfl⟩
  rcases f with s | c
  · refine w550935 (w987486 (w516496.val (hl (.inl 0)) (hl (.inl 1)) (hl (.inl 2))
      (fun a b c => ((s ![a, b, c] : SignType) : w654877)) fun a b c => ⟨_, rfl⟩) fun x => ?_) (by norm_num)
    simp only [w998883, Sum.elim_inl]
    congr 2; funext t; fin_cases t <;> rfl
  · exact w528417 ι 1 _ _ ⟨arg (.inl 0), c.2.1, fun _ => rfl⟩
      (w516496.w939384 (h.w994966 c.1) (g := fun x k => x (o k)) fun k => ⟨o k, id, fun _ => rfl⟩)

lemma w017639 [Fintype K] [Fintype N] [Nonempty V.w229600] (h : W.w163708 V dec enc) {nm : V.w229600 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {C : Type} [Fintype C] (hC : card C ≤ s)
    (arg : C → @w574571 V → ι) (rel : C → @w107230 V) :
    @w516496 W ι (s * (b + 12) + w630736 s b) fun x => ∏ c, @w107230.ev V (rel c) fun t => x (arg c t) := by
  let _ : Val := W
  rcases isEmpty_or_nonempty C with w819175 | ⟨⟨c0⟩⟩
  · exact w987486 w051011 fun x => by simp
  have : Nonempty ι := ⟨arg c0 (.inl 0)⟩
  have hL := w111536 (ι := ι ⊕ C × K) (J := C) (K1 := N ⊕ Fin V.a) (K2 := K) hC
    (by rw [Fintype.card_sum, Fintype.card_fin, h1]) h2
    (a := fun y c k => w501894 nm (rel c) (fun t => y (.inl (arg c t))) k) (o := fun y c k => y (.inr (c, k)))
    (w427070 nm enc) (fun c k => w459489 nm (rel c) (fun t => Sum.inl (arg c t)) k)
    fun c k => ⟨.inr (c, k), id, fun _ => rfl⟩
  have hP := w481191 (B := C × K) (w516496.w453232 (J := Option C) (s := fun j => Option.elim j (w630736 s b) fun _ => 10)
    (Φ := fun j y => Option.elim j (v777704 (∀ c, (fun k => y (.inr (c, k))) =
        w427070 nm enc fun k => w501894 nm (rel c) (fun t => y (.inl (arg c t))) k))
      fun c => w998883 dec (rel c) (fun t => y (.inl (arg c t))) fun k => y (.inr (c, k)))
    fun j => by
      cases j with
      | none => exact hL
      | some c => exact w475002 h (rel c) (fun t => Sum.inl (arg c t)) fun k => Sum.inr (c, k))
  refine w516496.mono hP ?_ fun x => ?_
  · simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_prod, h2]
    nlinarith
  · let w253539 : C × K → F := fun p => w427070 nm enc (w501894 nm (rel p.1) fun t => x (arg p.1 t)) p.2
    simp only [Fintype.prod_option, Option.elim, Sum.elim_inl, Sum.elim_inr]
    calc _ = ∑ y : C × K → F, v777704 (y = w253539) *
          ∏ c, w998883 dec (rel c) (fun t => x (arg c t)) fun k => y (c, k) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          congr 1; apply w279204; constructor
          · intro hy; funext ⟨c, k⟩; exact congrFun (hy c) k
          · rintro rfl c; rfl
      _ = _ := by rw [w967944]; exact Finset.prod_congr rfl fun c _ => w581993 h hn _ _

lemma w362316 [Fintype K] [Fintype N] [Nonempty V.w229600] (h : W.w163708 V dec enc) {nm : V.w229600 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {Θ : (v188849 T → ι → F) → w654877}
    (H : @w851932 V _ _ s Θ) : @w851932 W _ _ (s * (b + 13) + w630736 s b) Θ := by
  let _ : Val := W
  obtain ⟨A, w915899, _, _, arg, rel, hA, w177481, hΘ⟩ := H
  exact w322627 (w256543 (B := A) (w599661 (w017639 h hn h1 h2 w177481 arg rel))) (by nlinarith) hΘ

lemma w731748 [Nonempty V.w229600] (h : card V.w229600 * 2 ^ V.a ≤ 2 ^ b) :
    V.a ≤ b ∧ ∃ nm : V.w229600 → Fin (b - V.a) → F, nm.Injective := by
  have ha : V.a ≤ b := (Nat.pow_le_pow_iff_right (by norm_num)).mp
    ((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans h)
  refine ⟨ha, ?_⟩
  have hc : card V.w229600 ≤ card (Fin (b - V.a) → F) := by
    rw [show 2 ^ b = 2 ^ (b - V.a) * 2 ^ V.a by rw [← pow_add, Nat.sub_add_cancel ha]] at h
    simpa [Fintype.card_fun] using Nat.le_of_mul_le_mul_right h (by positivity)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨e, e.injective⟩

theorem w379299.w094047 [Fintype K] (h : W.w163708 V dec enc) (h1 : card V.w229600 * 2 ^ V.a ≤ 2 ^ b)
    (h2 : card K = b + 2) {α : ℕ} {I : Type} {Φ : I → (v188849 T → ι → F) → w654877} (H : @w379299 V _ _ _ s α Φ) :
    @w379299 W _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  let _ : Val := W
  obtain ⟨D, _, Θ, d, hD, H', hΦ⟩ := H
  refine ⟨D, ‹_›, Θ, d, hD, ?_, hΦ⟩
  rcases isEmpty_or_nonempty V.w229600 with hT | hT
  · refine w322627 (w851932.lift' (V := V) (V' := W) (fun t => isEmptyElim t) H') ?_ fun _ => rfl
    have : s ≤ (s + 2 ^ b) * (b + 1) ^ 3 := (Nat.le_add_right s _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    rw [mul_assoc]; exact this.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  obtain ⟨ha, nm, hn⟩ := w731748 h1
  refine w322627 (w362316 h hn (by rw [Fintype.card_fin, Nat.sub_add_cancel ha]) h2 H') ?_ fun _ => rfl
  have e1 : b + 1 ≤ (b + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have e2 : s * (b + 13) ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
  calc s * (b + 13) + w630736 s b ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) + w630736 s b := by gcongr
    _ = 24013 * ((s + 2 ^ b) * (b + 1) ^ 3) := by unfold w630736; ring
    _ ≤ 10 ^ 5 * ((s + 2 ^ b) * (b + 1) ^ 3) := by gcongr; norm_num
    _ = _ := by ring
end

def w791094 (b D : ℕ) (p : SignType × ℤ) : Fin (b + 2) → F :=
  Fin.cons (if p.1 = 0 then 0 else 1) (Fin.cons (if p.1 = 1 then 0 else 1) (w687516 b (p.2 + D).toNat))

lemma w886373 {D : ℕ} (hD : 2 * D < 2 ^ b) {p : SignType × ℤ} (hp : |p.2| ≤ D) :
    ((if w791094 b D p 0 = 0 then 0 else if w791094 b D p 1 = 0 then 1 else -1 : SignType),
      (w733006 (fun k : Fin b => w791094 b D p k.succ.succ) : ℤ) - D) = p := by
  obtain ⟨σ, h⟩ := p
  have hk : (fun k : Fin b => w791094 b D (σ, h) k.succ.succ) = w687516 b (h + D).toNat := by
    funext k; simp [w791094]
  have h1 := abs_le.mp hp
  have hlt : (h + D).toNat < 2 ^ b := by omega
  rw [hk, w042790 hlt]
  refine Prod.ext ?_ ?_
  · cases σ <;> simp [w791094]
  · simp only; omega

end
end w357961.v810778
