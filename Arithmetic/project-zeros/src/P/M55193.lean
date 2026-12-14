module
public import P.M36468
public import P.M88508
import P.M55494
import P.M44891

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

variable {ι κ κ' : Type} {T : ℕ}

def v930451 [Val] (w196953 : Frame) (i c : ℕ) (p : w926654) [Fintype ι] (f : (v188849 T → ι → F) → w654877)
    (g : (v188849 T → κ → F) → w654877) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (v188849 T → ι ⊕ A → F) → w654877) (r : (ι ⊕ A → F) → κ → F), card A ≤ p.S ∧
    w152878 p.s p.α L ∧ (∀ x, w225675 w196953.D (L x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ w988864 0 (i + p.f670928) (L x)) ∧ (∀ k, w843220 (r · k)) ∧
    ∀ h, w379601 w196953 h i p.f670928 c (fun z (_ _ : Unit) => f z) fun z _ _ => ∑ u : v188849 T → A → F,
      L (fun g => Sum.elim (z g) (u g)) * g fun h => r (Sum.elim (z h) (u h))

private lemma w887706 {φ : (κ → F) → F} {r : (ι → F) → κ → F} (hφ : w843220 φ) (hr : ∀ k, w843220 (r · k)) :
    w843220 fun x => φ (r x) := by
  obtain ⟨k, ψ, hψ⟩ := hφ
  obtain ⟨i, χ, hχ⟩ := hr k
  exact ⟨i, ψ ∘ χ, fun x => by simp [hψ, hχ]⟩

private lemma w454059 {A : Type} [Fintype A] {D a m : ℕ} (h : card A ≤ a) {w : (v188849 T → A → F) → w654877}
    (hw : ∀ u, w225675 D (w u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, w225675 D (w u) ≤ 2 ^ ((a + m) * 2 ^ T) := by
  exact (w749330 hw).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega)))

private lemma w257056 {m m' : ℕ} (h : m ≤ m') : (2 : ℝ) ^ (m * 2 ^ T) ≤ 2 ^ (m' * 2 ^ T) := by
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private lemma w379601.w881650 {w196953 : Frame} {h i k c m : ℕ} {Z Z' A : Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ' : Z → w654877} (H : w379601 w196953 h i k (c + m) (fun z (_ _ : Unit) => Φ z) fun z _ _ => Φ' z) (M : Z' → A → w654877)
    (r : Z' → A → Z) (he : ∀ z y, w988864 0 i (M z y)) (hn : ∀ z, ∑ y, w225675 w196953.D (M z y) ≤ 2 ^ m) :
    w379601 w196953 h i k c (fun z (_ _ : Unit) => ∑ y, M z y * Φ (r z y)) fun z _ _ => ∑ y, M z y * Φ' (r z y) := by
  exact ((H.v586620 (fun z (_ _ : Unit) y => M z y) (fun z _ _ y => r z y) (fun z _ _ y => he z y)
    (fun z _ _ => hn z)).v826170 (Equiv.punitProd Unit).symm).congr (fun _ _ _ => rfl) fun _ _ _ => rfl

private lemma Box.w856803 [Val] [Fintype ι] {w196953 : Frame} {h i : ℕ} {p q : w926654} {f : (v188849 T → ι → F) → w654877}
    (H : Box w196953 h i p f) (h0 : p.f670928 = q.f670928) (e : p.Le q) : Box w196953 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨e1, e2, w694113, w033666, w574061⟩ := e
  refine ⟨S, inferInstance, B, hS.trans w574061, w379299.mono hB w694113 w033666 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (w257056 e2), h0 ▸ (hn x).2⟩, fun c hc => ?_⟩
  rw [← h0]
  exact hR c (le_trans (by have := Nat.mul_le_mul_right (2 ^ T) e2; omega) hc)

section
variable [V : Val] [Fintype ι] [Fintype κ] [Fintype κ'] {w196953 : Frame} {i c c' s α a : ℕ} {p q : w926654}
  {f : (v188849 T → ι → F) → w654877} {g : (v188849 T → κ → F) → w654877} {k : (v188849 T → κ' → F) → w654877}
lemma v930451.mono (H : v930451 w196953 i c p f g) (hc : c' ≤ c) (h0 : p.f670928 = q.f670928) (h : p.Le q) : v930451 w196953 i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨e1, e2, w694113, w033666, w574061⟩ := h
  refine ⟨A, inferInstance, L, r, hA.trans w574061, w379299.mono hL w694113 w033666 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (w257056 e2), h0 ▸ (hn x).2⟩, hr, fun h => ?_⟩
  rw [← h0]
  exact (hR h).mono hc

lemma v930451.v376620 (H : w777142 s α a f g) : v930451 w196953 i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨A, inferInstance, L, r, hA, w379299.w933183 hL, fun x => ⟨by simpa using (hs x).w847700, (hs x).f670928⟩, hr,
    fun h => (w379601.v419109 _).congr (fun z _ _ => e z) fun _ _ _ => rfl⟩

lemma v930451.trans (H : v930451 w196953 i c p f g) (H' : v930451 w196953 (i + p.f670928) (c + (p.S + p.cm) * 2 ^ T) q g k) :
    v930451 w196953 i c (p + q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let f1 : (ι ⊕ (A ⊕ A') → F) → ι ⊕ A → F := fun y => Sum.elim (fun j => y (.inl j)) fun a => y (.inr (.inl a))
  let f2 : (ι ⊕ (A ⊕ A') → F) → κ ⊕ A' → F := fun y => Sum.elim (r (f1 y)) fun a => y (.inr (.inr a))
  have l1 : ∀ j, w843220 (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have w079641 : ∀ j, w843220 (f2 · j) := by
    rintro (j | a)
    exacts [w887706 (hr j) l1, ⟨_, id, fun _ => rfl⟩]
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => f1 (x g)) * L' (fun g => f2 (x g)), fun y => r' (f2 y),
    ?_, (hL.comp f1 l1).mul (hL'.comp f2 w079641), fun x => ⟨?_, ?_⟩, fun j => w887706 (hr' j) w079641, fun h => ?_⟩
  · simp only [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · have := w186693 (hn fun g => f1 (x g)).1 (hn' fun g => f2 (x g)).1
    rwa [← add_mul] at this
  · exact ((hn _).2.mono le_rfl (by change i + p.f670928 ≤ i + (p.f670928 + q.f670928); omega)).mul
      ((hn' _).2.mono le_rfl (by change i + p.f670928 + q.f670928 ≤ i + (p.f670928 + q.f670928); omega))
  · have H2 := w379601.w881650 (hR' h) (fun (z : v188849 T → ι → F) (u : v188849 T → A → F) => L fun g => Sum.elim (z g) (u g))
      (fun (z : v188849 T → ι → F) (u : v188849 T → A → F) g => r (Sum.elim (z g) (u g))) (fun z u => (hn _).2) fun z => w454059 hA fun u => (hn _).1
    refine ((hR h).trans H2).congr (fun _ _ _ => rfl) fun z _ _ => ?_
    rw [w237577]
    simp only [Finset.mul_sum, mul_assoc]
    rfl

lemma v930451.both (H : v930451 w196953 i c p f g) (hk : ∀ x, w849728 (k x)) : v930451 w196953 i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let f1 : ((κ' ⊕ ι) ⊕ A → F) → ι ⊕ A → F := fun y => Sum.elim (fun j => y (.inl (.inr j))) fun a => y (.inr a)
  have l1 : ∀ j, w843220 (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have w079641 : ∀ j, w843220 fun y : (κ' ⊕ ι) ⊕ A → F => Sum.elim (fun j => y (.inl (.inl j))) (r (f1 y)) j := by
    rintro (j | j)
    exacts [⟨_, id, fun _ => rfl⟩, w887706 (hr j) l1]
  refine ⟨A, inferInstance, fun x => L fun g => f1 (x g),
    fun y => Sum.elim (fun j => y (.inl (.inl j))) (r (f1 y)), hA, hL.comp f1 l1, fun x => hn _, w079641, fun h => ?_⟩
  refine (w379601.w881650 (m := 0) (hR h) (fun (z : v188849 T → κ' ⊕ ι → F) (_ : Unit) => k fun g j => z g (.inl j))
    (fun z _ g j => z g (.inr j)) (fun _ _ => (hk _).f670928) fun _ => ?_).congr (fun z _ _ => ?_) fun z _ _ => ?_
  · simpa using (hk _).w847700
  · rw [Fintype.sum_unique]
    rfl
  · simp only [Fintype.sum_unique, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _
end

lemma w537033 (𝓛 : w412838) (Φ : (v188849 𝓛.T → 𝓛.w464435 × 𝓛.w102026 → F) → w654877) :
    w777142 (card 𝓛.w464435 * card 𝓛.w812906 * 2 ^ (𝓛.l + 1)) 0 (card 𝓛.w464435 * card 𝓛.w812906 * 2 ^ (𝓛.l + 1)) (𝓛.v382616 Φ)
      (both (w362597 (J := 𝓛.w779882) (w613442 := 𝓛.w613442) (Kv := v188849 (𝓛.l + 1))) Φ) := by
  let _ : Val := Val.v509967
  let P : (𝓛.w775528 ⊕ (𝓛.w464435 × 𝓛.w812906) × v188849 (𝓛.l + 1) → F) → Prop :=
    fun z => ∀ s j, z (.inl (.inl (.inr (.inl s, .inl true)))) = 0 → z (.inr (s, j)) = 0
  have hP : w516496 (card 𝓛.w464435 * card 𝓛.w812906 * 2 ^ (𝓛.l + 1)) fun z => v777704 (P z) := by
    refine w550935 (w624417 fun s => w624417 fun j => w722664
      (f := fun z : 𝓛.w775528 ⊕ (𝓛.w464435 × 𝓛.w812906) × v188849 (𝓛.l + 1) → F => z (.inl (.inl (.inr (.inl s, .inl true)))))
      (g := fun z : 𝓛.w775528 ⊕ (𝓛.w464435 × 𝓛.w812906) × v188849 (𝓛.l + 1) → F => z (.inr (s, j)))
      (k := fun z : 𝓛.w775528 ⊕ (𝓛.w464435 × 𝓛.w812906) × v188849 (𝓛.l + 1) → F => z (.inr (s, j))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a b _ => a = 0 → b = 0) (le_of_eq ?_)
    simp [Fintype.card_prod, ZMod.card, mul_assoc]
  let r : (𝓛.w775528 ⊕ (𝓛.w464435 × 𝓛.w812906) × v188849 (𝓛.l + 1) → F) →
      (𝓛.w779882 × ((Bool ⊕ 𝓛.w613442) ⊕ v188849 (𝓛.l + 1))) ⊕ 𝓛.w464435 × 𝓛.w102026 → F := fun y =>
    Sum.elim (fun p => p.2.elim (fun k => y (.inl (.inl (.inr (p.1, k))))) (𝓛.w312279 (fun c => y (.inl c)) (fun a => y (.inr a)) p.1))
      fun p => p.2.elim (fun k => y (.inl (.inl (.inl (p.1, k))))) fun s => y (.inr ((p.1, s.1), s.2))
  have hr : ∀ k, w843220 (r · k) := by
    rintro (⟨i, k | j⟩ | ⟨w, k | s⟩)
    · exact ⟨_, id, fun _ => rfl⟩
    · rcases i with s | p | u <;> exact ⟨_, id, fun _ => rfl⟩
    · exact ⟨_, id, fun _ => rfl⟩
    · exact ⟨_, id, fun _ => rfl⟩
  refine ⟨(𝓛.w464435 × 𝓛.w812906) × v188849 (𝓛.l + 1), inferInstance, fun x => ∏ g, v777704 (P (x g)), r, le_of_eq ?_, w379299.v807956 hP,
    fun x => w849728.v227210 fun _ => w849728.v777704 _, hr, fun x => ?_⟩
  · simp [Fintype.card_prod, ZMod.card]
  simp only [w781523]
  exact Finset.sum_congr rfl fun u _ => rfl

def w274266 [Val] (w196953 : Frame) (𝓛 : w412838) (E : (𝓛.w102026 → F) → w654877) (h i₁ k₁ c m i₂ r : ℕ) (p : w926654) : Prop :=
  ∃ mid : (v188849 𝓛.T → 𝓛.w775528 → F) → w654877,
    w379601 w196953 h i₁ k₁ c (fun z (_ _ : Unit) => 𝓛.v382616 (w174206 E) z) (fun z _ _ => mid z) ∧
    (∀ x, w225675 w196953.D (mid x) ≤ 2 ^ (m * 2 ^ 𝓛.T) ∧ w988864 0 (i₁ + k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i + p.f670928 ≤ r → Box w196953 h i p mid

theorem w307489 [Val] {w196953 : Frame} {𝓛 : w412838} {E : (𝓛.w102026 → F) → w654877} [Fintype κ] {g : (v188849 𝓛.T → κ → F) → w654877}
    {h i₁ c i₂ r : ℕ} {p q : w926654} (H : v930451 w196953 i₁ c p (𝓛.v382616 (w174206 E)) g) (hg : ∀ x, w849728 (g x))
    (hi : i₁ + p.f670928 ≤ i₂) (B : ∀ i, i₂ ≤ i → i + q.f670928 ≤ r → Box w196953 h i q g) :
    w274266 w196953 𝓛 E h i₁ p.f670928 c (p.S + p.cm) i₂ r (q + ⟨0, p.S + p.cm, p.s + p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, r', hA, hL, hn, hr, hR⟩ := H
  let mid : (v188849 𝓛.T → 𝓛.w775528 → F) → w654877 :=
    fun z => ∑ u : v188849 𝓛.T → A → F, L (fun g => Sum.elim (z g) (u g)) * g fun h => r' (Sum.elim (z h) (u h))
  refine ⟨mid, hR h, fun x => ⟨?_, w988864.v078602 fun u _ => (hn _).2.mul (hg _).f670928⟩, fun i w264240 hir => ?_⟩
  · calc _ ≤ _ := w645316 _ _
      _ ≤ _ := Finset.sum_le_sum fun u _ => w162205.trans (mul_le_of_le_one_right (w603083 _ _) (hg _).w847700)
      _ ≤ _ := w454059 hA fun u => (hn _).1
  let f1 : ((𝓛.w775528 ⊕ Bool × Empty) ⊕ A → F) → 𝓛.w775528 ⊕ A → F :=
    fun y => Sum.elim (fun j => y (.inl (.inl j))) fun a => y (.inr a)
  have l1 : ∀ j, w843220 (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have := Box.v239660 (f := mid) (S := Empty) (e := 0) (m := p.cm) (fun x => L fun g => f1 (x g)) (fun y => r' (f1 y))
    (fun j => w887706 (hr j) l1) (hL.comp f1 l1)
    (fun x => ⟨(hn _).1, (hn _).2.mono le_rfl (by omega)⟩) (fun c' _ => (w379601.v419109 _).congr (fun z a b => by
      rw [Subsingleton.elim a b, w147641 rfl, mul_one]; rfl) fun _ _ _ => rfl) (B i w264240 (le_trans (by show i + q.f670928 ≤ i + (q.f670928 + 0); omega) hir))
  refine Box.w856803 this (by show 0 + q.f670928 = q.f670928 + 0; omega) ?_
  show 0 + q.f670928 ≤ q.f670928 + 0 ∧ p.cm + card A + q.cm ≤ q.cm + (p.S + p.cm) ∧ p.s + card A + q.s ≤ q.s + (p.s + p.S) ∧
    p.α + q.α ≤ q.α + p.α ∧ card Empty + q.S ≤ q.S + 0
  simp only [Fintype.card_empty]
  omega

lemma w350669 {Q w102026 : Type} [Fintype Q] {t : ℕ} (E : (w102026 → F) → w654877) :
    w777142 0 0 0 (w174206 (T := T) (J := Q × v188849 t) E)
      (w174206 (J := Q) fun x : v188849 t × w102026 → F => ∏ g, E fun k => x (g, k)) := by
  have hr : ∀ j : Q × v188849 t × w102026, w843220 fun y : (Q × v188849 t) × w102026 → F => y ((j.1, j.2.1), j.2.2) :=
    fun j => ⟨_, id, fun _ => rfl⟩
  convert w777142.comp (T := T) (g := w174206 (J := Q) fun x : v188849 t × w102026 → F => ∏ g, E fun k => x (g, k))
    (fun y j => y ((j.1, j.2.1), j.2.2)) hr using 1
  funext x
  simp only [w174206, Fintype.prod_prod_type]

end
end w357961.v810778
