module

public import P.M05497
public import P.M08076
public import P.M77173

@[expose] public section

namespace w357961.v810778.v335278
open Finset w933934 Classical
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section
attribute [local instance] Val.v509967

variable {J w613442 Kg : Type} [Fintype J]

def w765907 (d : J → Bool ⊕ w613442 → F) (π : J → J) (z : J × Bool) : J × Bool :=
  if d z.1 (.inl true) = 1 then (π z.1, z.2) else (z.1, !z.2)
def w616463 (d : J → Bool ⊕ w613442 → F) (z : J × Bool) : F :=
  if d z.1 (.inl true) = 1 then d z.1 (.inl false) else cond z.2 1 0
def w724675 (w : ℕ) (d : J → Bool ⊕ w613442 → F) (z : J × Bool) : w613442 ⊕ Fin w → F :=
  Sum.elim (fun k => d z.1 (.inr k)) fun i =>
    if d z.1 (.inl true) = 1 then w687516 w (cond z.2 1 0) i else w687516 w (w899098 z.1 + 2) i

lemma w365695 {w : ℕ} (hw : card J + 2 ≤ 2 ^ w) {d : J → Bool ⊕ w613442 → F} {π : J → J} (h : v601406 d π) :
    w427199 (w724675 w d) (w616463 d) (w765907 d π) := by
  have w554971 : ∀ a b, a < card J + 2 → b < card J + 2 → ((fun i => w687516 w a i) = (fun i => w687516 w b i) ↔ a = b) :=
    fun a b ha hb => ⟨fun e => by rw [← w042790 (ha.trans_le hw), show w687516 w a = w687516 w b from e, w042790 (hb.trans_le hw)],
      fun e => by rw [e]⟩
  have small : ∀ b : Bool, cond b 1 0 < 2 := by decide
  rintro ⟨i, a⟩ ⟨j, b⟩
  have := w572574 i; have := w572574 j; have := small a; have := small b
  simp only [w724675, w616463, w765907, Sum.elim_eq_iff]
  by_cases hi : d i (.inl true) = 1 <;> by_cases hj : d j (.inl true) = 1 <;>
    simp only [hi, hj, ite_true, ite_false, Prod.mk.injEq] <;> rw [w554971 _ _ (by omega) (by omega)]
  · obtain ⟨r, m⟩ := (h i).2.2 hi
    have m := m j
    simp only [v244647, hi, hj, true_and, ← funext_iff] at m
    rw [m]
    refine ⟨fun ⟨⟨e, c⟩, r'⟩ => ⟨e.resolve_left fun q => r' (by rw [q]), ?_⟩, fun ⟨e, c⟩ => ?_⟩
    · revert c; cases a <;> cases b <;> simp
    · exact ⟨⟨.inr e, by rw [c]⟩, e ▸ r⟩
  · exact iff_of_false (fun e => by omega) fun e => hj (((h i).2.2 hi).2 j |>.2 (.inr e.1)).2.1
  · exact iff_of_false (fun e => by omega) fun e => hi (e.1 ▸ hj)
  · rw [add_left_inj, w815024.eq_iff]
    refine ⟨fun ⟨⟨_, e⟩, c⟩ => ⟨e.symm, ?_⟩, fun ⟨e, c⟩ => ⟨⟨by rw [e], e.symm⟩, ?_⟩⟩
    · revert c; cases a <;> cases b <;> simp
    · subst c; cases a <;> simp

omit [Fintype J] in
lemma w507034 {X : Type} {w : ℕ} {p : X → Fin (w + 1) → F} {n : X → ℕ} {σ : X → X} (hp : ∀ z, w733006 (p z) = n z)
    (h : ∀ x y, n x / 2 = n y / 2 ∧ n x % 2 ≠ n y % 2 ↔ y = σ x) :
    w427199 (fun z (i : Fin w) => p z i.succ) (fun z => p z 0) σ := fun x y => by
  have := ZMod.val_lt (p x 0); have := ZMod.val_lt (p y 0)
  beta_reduce
  rw [← h, ← hp, ← hp, w971025, w971025, ← w323031.eq_iff, Ne, ← (ZMod.val_injective 2).eq_iff]
  omega

omit [Fintype J] in
lemma w351926 {A C : Finset J} {σ : J × Bool → J × Bool} {s : J × Bool → F} {v : F} (hσ : σ.Injective)
    (hs : ∀ z, s (σ z) = s z + 1) (hC : ∀ j ∈ C, (σ (j, false)).1 ∈ C)
    (h1 : ∀ i ∈ C, ∀ j ∈ C, (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j)
    (hA : ∀ j ∈ A, j ∈ C ∧ s (j, false) = v) : 2 * #A ≤ #C + 1 := by
  have fst : ∀ j, ¬ (σ (j, false)).2 = true → ((σ (j, false)).1, false) = σ (j, false) := fun j h =>
    Prod.ext rfl (Bool.eq_false_iff.2 h).symm
  have a := card_sdiff_add_card_eq_card (show A ⊆ C from fun j h => (hA j h).1)
  have b := card_filter_add_card_filter_not (s := A) fun j => (σ (j, false)).2 = true
  have c : #{j ∈ A | (σ (j, false)).2 = true} ≤ 1 := card_le_one.2 fun i hi j hj =>
    h1 i (hA i (mem_filter.1 hi).1).1 j (hA j (mem_filter.1 hj).1).1 (mem_filter.1 hi).2 (mem_filter.1 hj).2
  have d : #{j ∈ A | ¬ (σ (j, false)).2 = true} ≤ #(C \ A) := by
    refine card_le_card_of_injOn (fun j => (σ (j, false)).1) (fun j hj => ?_) fun i hi j hj e => ?_
    · obtain ⟨w630743, w367541⟩ := mem_filter.1 hj
      refine mem_sdiff.2 ⟨hC j (hA j w630743).1, fun h => ?_⟩
      have := (hA _ h).2
      rw [fst j w367541, hs, (hA j w630743).2] at this
      simp at this
    · refine congrArg Prod.fst (hσ ?_ : (i, false) = (j, false))
      rw [← fst i (mem_filter.1 hi).2, ← fst j (mem_filter.1 hj).2, show (σ (i, false)).1 = _ from e]
  omega

variable [Fintype w613442] [Fintype Kg]

def v233583 (c : J × ((Bool ⊕ w613442) ⊕ Kg) → F) (j : J) (i : Fin (card (Bool ⊕ Kg))) : F :=
  c (j, Sum.map .inl id ((Fintype.equivFin _).symm i))
omit [Fintype J] [Fintype w613442] in
lemma w370395 (c : J × ((Bool ⊕ w613442) ⊕ Kg) → F) (i j : J) : w733006 (v233583 c i) = w733006 (v233583 c j) ↔
    (∀ b, c (i, .inl (.inl b)) = c (j, .inl (.inl b))) ∧ ∀ t, c (i, .inr t) = c (j, .inr t) := by
  rw [w323031.eq_iff, funext_iff, (Fintype.equivFin _).surjective.forall]
  simp [v233583]

def w595419 (z : J × Bool) : ℕ := cond z.2 (card J) 0 + w899098 z.1
lemma w746707 : (w595419 : J × Bool → ℕ).Injective := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have := w572574 i; have := w572574 j
  cases a <;> cases b <;> simp only [w595419, cond] at h
  exacts [by rw [w815024 (show w899098 i = w899098 j by omega)], by omega, by omega, by rw [w815024 (show w899098 i = w899098 j by omega)]]
lemma w402682 (z : J × Bool) : w595419 z < 2 * card J := by
  have := w572574 z.1
  unfold w595419
  cases z.2 <;> simp only [cond] <;> omega

lemma w654594 {n σ : ℕ} (h : n ≤ 2 ^ σ) : 2 * n < 2 ^ (σ + 2) ∧ n + 2 ≤ 2 ^ (σ + 2) := by
  have := Nat.two_pow_pos σ
  rw [pow_add]; omega

lemma w807663 {σ : ℕ} (w513829 : card J ≤ 2 ^ σ) (π : (J × ((Bool ⊕ w613442) ⊕ Kg) → F) → J → J)
    (ν : (J × ((Bool ⊕ w613442) ⊕ Kg) → F) → J × Bool → J × Bool)
    (hν : ∀ c x y, v585129 (fun z => w733006 (v233583 c z.1) * 2 ^ (σ + 2) + w595419 z) x / 2 =
      v585129 (fun z => w733006 (v233583 c z.1) * 2 ^ (σ + 2) + w595419 z) y / 2 ∧
      v585129 (fun z => w733006 (v233583 c z.1) * 2 ^ (σ + 2) + w595419 z) x % 2 ≠
      v585129 (fun z => w733006 (v233583 c z.1) * 2 ^ (σ + 2) + w595419 z) y % 2 ↔ y = ν c x) :
    v747052 (fun x : J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J → F => v601406 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (5 * 10 ^ 6 * card J * (card w613442 + card Kg + σ + 1) ^ 3) fun x => (fun j => x (.inr j)) = fun j =>
      v992182 (w765907 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false))) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, w051011, fun x _ => by simp [funext_iff]⟩
  let ι := (J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2))
  let c := fun (x : ι → F) i => x (.inl (.inl i))
  let d := fun (x : ι → F) j k => x (.inl (.inl (j, .inl k)))
  let u := fun (x : ι → F) z k => x (.inr (z, k))
  have hX : card (J × Bool) < 2 ^ (σ + 2) := by simpa [mul_comm] using (w654594 w513829).1
  have hd : ∀ z : J × Bool, w595419 z < 2 ^ (σ + 2) := fun z => (w402682 z).trans (w654594 w513829).1
  have f1 : w646382 _ fun x => v777704 (∀ z, u x z (.inl false) = w616463 (d x) z) := w624417 fun z =>
    w722664 (g := (d · z.1 (.inl true))) (k := (d · z.1 (.inl false))) (.v910903 _) (.v910903 _) (.v910903 _)
      fun o a r => o = if a = 1 then r else cond z.2 1 0
  have f2 := w596141 hX w746707 hd (k := fun x z => v233583 (c x) z.1) (p := fun x z i => u x z (.inr i))
    (fun _ _ => .v910903 _) fun _ _ => .v910903 _
  have w207706 := w118530 hX (T := fun x => w724675 (σ + 2) (d x)) (S := fun x z (i : Fin (σ + 1)) => u x z (.inr i.succ))
    (r := fun x z => u x z (.inl false)) (r' := fun x z => u x z (.inr 0)) (o := fun x z => u x z (.inl true))
    (by
      rintro z (k | i)
      exacts [.v910903 _, w843220.map (Φ := (d · z.1 (.inl true))) (.v910903 _) fun a => if a = 1 then _ else _])
    (fun _ _ => .v910903 _) (fun _ => .v910903 _) (fun _ => .v910903 _) (fun _ => .v910903 _)
    (fun x => w765907 (d x) (π (c x))) fun x => ν (c x)
  have w816711 : w646382 _ fun x : ι → F => v777704 (∀ j, x (.inl (.inr j)) = u x (j, false) (.inl true) + d x j (.inl false)) :=
    w624417 fun j => w722664 (.v910903 _) (.v910903 _) (.v910903 _) fun o a r => o = a + r
  refine (v747052.elim ((v747052.v376620 (w782360 f1 f2) fun _ _ => .rfl).v873474 ((w207706.mono le_rfl (fun x h => ⟨?_, ?_⟩)
    fun _ _ => .rfl).v873474 (v747052.v376620 w816711 fun _ _ => .rfl)))
    (fun x t => t.2.elim (fun b => cond b (v992182 (w765907 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (ν fun i => x (.inl i)) t.1) (w616463 (fun j k => x (.inl (j, .inl k))) t.1))
      (w687516 (σ + 2) (v585129 (fun z => w733006 (v233583 (fun i => x (.inl i)) z.1) * 2 ^ (σ + 2) + w595419 z) t.1)))
    fun x b h => ?_).mono ?_ (fun _ h => h) fun _ _ => .rfl
  · rw [funext h.2.1]; exact w365695 (w654594 w513829).2 h.1
  · exact w507034 h.2.2 (hν _)
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool]
    generalize card J = n, card w613442 = k, card Kg = g
    obtain ⟨β, hβ⟩ : ∃ β, β = k + g + σ + 1 := ⟨_, rfl⟩
    have a1 : 3000 * (n * 2) * (2 + g + 2 * (σ + 2) + 1) * (σ + 2 + 2) ^ 2 ≤
        3000 * (n * 2) * (7 * β) * (4 * β) ^ 2 := by gcongr <;> omega
    have a2 : 20000 * (n * 2) * (k + (σ + 2) + (σ + 1) + (σ + 2) + 1) * (σ + 2 + 2) ^ 2 ≤
        20000 * (n * 2) * (6 * β) * (4 * β) ^ 2 := by gcongr <;> omega
    have a3 : n * (σ + 1) ≤ n * β ^ 3 := Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_self_pow three_ne_zero β))
    rw [← hβ]
    nlinarith [Nat.zero_le (n * σ)]
  simp only [c, d, u, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨funext ?_, funext fun j => by rw [h4, h3]⟩, fun ⟨h1, h2⟩ => ?_⟩
  · rintro ⟨z, (_ | _) | i⟩
    exacts [h1 z, h3 z, congrFun (w348184 (h2 z)) i]
  · subst h1
    exact ⟨⟨fun _ => rfl, fun z => w042790 ((w606565 _ z).trans_lt hX)⟩, fun _ => rfl, congrFun h2⟩

lemma v189190 {σ : ℕ} (w513829 : card J ≤ 2 ^ σ) : ∃ t : (J × ((Bool ⊕ w613442) ⊕ Kg) → F) → J → F,
    w523590 (10 ^ 8 * card J * (card w613442 + card Kg + σ + 1) ^ 3) t ∧ ∀ c, w071100 (fun j k => c (j, .inl k)) →
      (∀ i j, v244647 (fun j k => c (j, .inl k)) i j → t c i = t c j) ∧ ∀ (γ : Kg → F) (ρ v : F),
        2 * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) ∧ t c j = v} ≤
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k} + 1 := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨0, w987486 w051011 fun x => by simp [funext_iff], fun c _ => ⟨fun i => isEmptyElim i, by simp⟩⟩
  choose π hπ using fun c : J × ((Bool ⊕ w613442) ⊕ Kg) → F => v308409 fun j k => c (j, .inl k)
  choose ν w450665 w948310 w986990 using fun c : J × ((Bool ⊕ w613442) ⊕ Kg) → F => w372563 (fun j => w733006 (v233583 c j)) w746707
    (W := 2 ^ (σ + 2)) (fun z => (w402682 z).trans (w654594 w513829).1) fun i j => by
      have := w572574 i
      simp only [w595419, cond]; omega
  have w985925 : w646382 _ fun c : J × ((Bool ⊕ w613442) ⊕ Kg) → F => v777704 (w071100 fun j k => c (j, .inl k)) :=
    w987486 (w609473 (w043679 (Kv := Empty) le_rfl w513829 le_rfl) fun p => (p.1, p.2.map id Empty.elim)) fun c => by
      simp [w682678]
  have w917848 := v747052.v333875 (g := fun c j => v992182 (w765907 (fun j k => c (j, .inl k)) (π c)) (ν c) (j, false) +
    c (j, .inl (.inl false))) w985925 ((w807663 w513829 π ν w450665).mono le_rfl (fun _ h => hπ _ h) fun _ _ => .rfl)
  refine ⟨_, w512910 w917848 ?_, fun c hc => ?_⟩
  · have := Fintype.card_pos (α := J)
    simp only [Fintype.card_empty]
    generalize card J = n, card w613442 = k, card Kg = g at *
    obtain ⟨β, hβ⟩ : ∃ β, β = k + g + σ + 1 := ⟨_, rfl⟩
    have a1 : n * (k + 0 + 2 * σ + 4) * (σ + 1) ^ 2 ≤ n * (4 * β) * β ^ 2 := by gcongr <;> omega
    have a2 : n * 1 ≤ n * β ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [← hβ]
    nlinarith
  have m1 := w365695 (w654594 w513829).2 (hπ c hc)
  have w066881 := w507034 (w := σ + 1) (fun z => w042790 ((w606565 _ z).trans_lt
    (by simpa [mul_comm] using (w654594 w513829).1))) (w450665 c)
  have fl := w853784 m1.w236211 m1.v164908 w066881.w236211 w066881.v164908
  simp only [ite_eq_left hc]
  refine ⟨fun i j m => ?_, fun γ ρ v => ?_⟩
  · obtain ⟨r, e⟩ := (hπ c hc i).2.2 m.1
    rcases (e j).1 m with rfl | rfl
    · rfl
    have := (fl (i, false)).1
    rw [w765907, ite_eq_left m.1] at this
    have two : ∀ s a b : F, a ≠ b → s + a = s + 1 + b := by decide
    exact this ▸ two _ _ _ r
  · refine w351926 (v := v - ρ) (Function.Involutive.injective w066881.w236211) (fun z => (fl z).2) (fun j h => ?_)
      (fun i a j b => ?_) fun j h => ?_ <;> simp only [mem_filter, mem_univ, true_and] at *
    · have := (w370395 c _ _).1 (w948310 c (j, false))
      simpa only [this.1, this.2] using h
    · refine w986990 c i j ((w370395 c _ _).2 ⟨?_, fun t => (a.2.2 t).trans (b.2.2 t).symm⟩)
      rintro (_ | _)
      exacts [a.2.1.trans b.2.1.symm, a.1.trans b.1.symm]
    · exact ⟨h.1, by rw [← h.2, h.1.2.1, add_sub_cancel_right]⟩

end
end w357961.v810778.v335278
