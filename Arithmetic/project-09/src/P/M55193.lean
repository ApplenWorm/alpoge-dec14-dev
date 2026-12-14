module

public import P.M36468
public import P.M88508
import P.M55494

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
  obtain ⟨k, ψ, e⟩ := hφ
  simpa only [e] using (hr k).map ψ

private lemma w343304 {A : Type} [Fintype A] {a : ℕ} (h : card A ≤ a) :
    card (v188849 T → A → F) ≤ 2 ^ (a * 2 ^ T) := by
  have : card (v188849 T → A → F) = 2 ^ (card A * 2 ^ T) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
  rw [this]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ h)

private lemma w454059 {A : Type} [Fintype A] {D a m : ℕ} (h : card A ≤ a) {w : (v188849 T → A → F) → w654877}
    (hw : ∀ u, w225675 D (w u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, w225675 D (w u) ≤ 2 ^ ((a + m) * 2 ^ T) := by
  rw [add_mul]
  exact w243307 (w343304 h) hw

private lemma w257056 {m m' : ℕ} (h : m ≤ m') : (2 : ℝ) ^ (m * 2 ^ T) ≤ 2 ^ (m' * 2 ^ T) :=
  pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ h)

private lemma w379601.w881650 {w196953 : Frame} {h i k c m : ℕ} {Z Z' A : Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ' : Z → w654877} (H : w379601 w196953 h i k (c + m) (fun z (_ _ : Unit) => Φ z) fun z _ _ => Φ' z) (M : Z' → A → w654877)
    (r : Z' → A → Z) (he : ∀ z y, w988864 0 i (M z y)) (hn : ∀ z, ∑ y, w225675 w196953.D (M z y) ≤ 2 ^ m) :
    w379601 w196953 h i k c (fun z (_ _ : Unit) => ∑ y, M z y * Φ (r z y)) fun z _ _ => ∑ y, M z y * Φ' (r z y) :=
  (H.v586620 (T' := Unit) (fun z _ _ => M z) (fun z _ _ => r z) (fun z _ _ => he z) fun z _ _ => hn z).v826170
    (Equiv.punitProd Unit).symm

private lemma Box.w856803 [Val] [Fintype ι] {w196953 : Frame} {h i : ℕ} {p q : w926654} {f : (v188849 T → ι → F) → w654877}
    (H : Box w196953 h i p f) (h0 : p.f670928 = q.f670928) (e : p.Le q) : Box w196953 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, w694113, w033666⟩ := e
  refine ⟨S, _, B, hS.trans w033666, hB.mono e2 w694113 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (w257056 e1), h0 ▸ (hn x).2⟩, fun c hc => h0 ▸ hR c ?_⟩
  have := Nat.mul_le_mul_right (2 ^ T) e1
  omega

section
variable [V : Val] [Fintype ι] [Fintype κ] [Fintype κ'] {w196953 : Frame} {i c c' s α a : ℕ} {p q : w926654}
  {f : (v188849 T → ι → F) → w654877} {g : (v188849 T → κ → F) → w654877} {k : (v188849 T → κ' → F) → w654877}
lemma v930451.mono (H : v930451 w196953 i c p f g) (hc : c' ≤ c) (h0 : p.f670928 = q.f670928) (h : p.Le q) : v930451 w196953 i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨-, e1, e2, w694113, w033666⟩ := h
  exact ⟨A, _, L, r, hA.trans w033666, hL.mono e2 w694113 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (w257056 e1), h0 ▸ (hn x).2⟩, hr, fun h => h0 ▸ (hR h).mono hc⟩

lemma v930451.v376620 (H : w777142 s α a f g) : v930451 w196953 i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  exact ⟨A, _, L, r, hA, w379299.lift' (V := Val.v509967) (fun t => Empty.elim t) hL,
    fun x => ⟨by simpa using (hs x).w847700, (hs x).f670928⟩, hr,
    fun h => (w379601.v419109 _).congr (fun z _ _ => e z) fun _ _ _ => rfl⟩

lemma v930451.trans (H : v930451 w196953 i c p f g) (H' : v930451 w196953 (i + p.f670928) (c + (p.S + p.cm) * 2 ^ T) q g k) :
    v930451 w196953 i c (p + q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let fst (x : ι ⊕ A ⊕ A' → F) (j : ι ⊕ A) : F := x (j.map id .inl)
  let snd (x : ι ⊕ A ⊕ A' → F) : κ ⊕ A' → F := Sum.elim (r (fst x)) fun j => x (.inr (.inr j))
  have w978864 z u v : fst (Sum.elim z (Sum.elim u v)) = Sum.elim z u := by ext (j | j) <;> rfl
  have w668880 z u v : snd (Sum.elim z (Sum.elim u v)) = Sum.elim (r (Sum.elim z u)) v := by
    simp only [snd, w978864, Sum.elim_inr]
  have w157942 : ∀ j, w843220 (snd · j) := by
    rintro (j | j)
    exacts [(hr j).w876644 _, .v910903 _]
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => fst (x g)) * L' fun g => snd (x g), fun x => r' (snd x), ?_,
    (hL.w876644 _).mul (hL'.comp snd w157942), fun x => ⟨?_, ?_⟩, fun j => w887706 (hr' j) w157942, fun h => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · exact (w186693 (hn _).1 (hn' _).1).trans (le_of_eq (by rw [← add_mul]; rfl))
  · show w988864 0 (i + (p.f670928 + q.f670928)) _
    rw [← add_assoc]
    exact ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (hn' _).2
  · have second := (hR' h).w881650
      (fun (z : v188849 T → ι → F) (u : v188849 T → A → F) => L fun g => Sum.elim (z g) (u g))
      (fun z u g => r (Sum.elim (z g) (u g))) (fun z u => (hn _).2) fun z => w454059 hA fun u => (hn _).1
    refine ((hR h).trans second).congr (fun _ _ _ => rfl) fun z _ _ => ?_
    simp only [w237577, w978864, w668880, mul_sum, mul_assoc]

lemma v930451.both (H : v930451 w196953 i c p f g) (hk : ∀ x, w849728 (k x)) : v930451 w196953 i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let own (x : (κ' ⊕ ι) ⊕ A → F) (j : ι ⊕ A) : F := x (j.map .inr id)
  have w249856 z u : own (Sum.elim z u) = Sum.elim (fun j => z (.inr j)) u := by ext (j | j) <;> rfl
  refine ⟨A, _, fun x => L fun g => own (x g), fun x => Sum.elim (fun j => x (.inl (.inl j))) (r (own x)), hA,
    hL.w876644 _, fun x => hn _, ?_, fun h => ?_⟩
  · rintro (j | j)
    exacts [.v910903 _, (hr j).w876644 _]
  · have w453731 := w379601.w881650 (c := c) (m := 0) (hR h)
      (fun (z : v188849 T → κ' ⊕ ι → F) (_ : Unit) => k fun g j => z g (.inl j)) (fun z _ g j => z g (.inr j))
      (fun z _ => (hk _).f670928) fun z => by simpa using (hk _).w847700
    refine w453731.congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp only [v810778.both, Fintype.sum_unique]
    · simp only [v810778.both, Fintype.sum_unique, w249856, Sum.elim_inl, Sum.elim_inr, mul_sum, mul_left_comm]
end

lemma w537033 (𝓛 : w412838) (Φ : (v188849 𝓛.T → 𝓛.w464435 × 𝓛.w102026 → F) → w654877) :
    w777142 (card 𝓛.w464435 * card 𝓛.w812906 * 2 ^ (𝓛.l + 1)) 0 (card 𝓛.w464435 * card 𝓛.w812906 * 2 ^ (𝓛.l + 1)) (𝓛.v382616 Φ)
      (both (w362597 (J := 𝓛.w779882) (w613442 := 𝓛.w613442) (Kv := v188849 (𝓛.l + 1))) Φ) := by
  let A := (𝓛.w464435 × 𝓛.w812906) × v188849 (𝓛.l + 1)
  have hA : card A = card 𝓛.w464435 * card 𝓛.w812906 * 2 ^ (𝓛.l + 1) := by
    simp only [A, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨A, inferInstance,
    fun x => ∏ g, v777704 (∀ a : A, x g (.inl (.inl (.inr (.inl a.1, .inl true)))) = 0 → x g (.inr a) = 0),
    fun x => Sum.elim
      (fun p => p.2.elim (fun k => x (.inl (.inl (.inr (p.1, k)))))
        (𝓛.w312279 (fun j => x (.inl j)) (fun a => x (.inr a)) p.1))
      fun p => p.2.elim (fun k => x (.inl (.inl (.inl (p.1, k))))) fun s => x (.inr ((p.1, s.1), s.2)),
    hA.le, ?_, fun x => w849728.v227210 fun g => w849728.v777704 _, ?_, fun x => ?_⟩
  · let _ := Val.v509967
    have v (j : 𝓛.w775528 ⊕ A) : w843220 fun x : 𝓛.w775528 ⊕ A → F => x j := .v910903 j
    exact w379299.v807956 (w550935 (w624417 fun a : A => w722664 (v (.inl (.inl (.inr (.inl a.1, .inl true))))) (v (.inr a))
      (v (.inr a)) fun b w _ => b = 0 → w = 0) (by rw [hA, mul_one]))
  · rintro (⟨s | q | u, k | j⟩ | ⟨w, k | s⟩) <;> exact .v910903 _
  · simp only [w412838.v382616, both, w362597, w781523, A, Prod.forall, Sum.elim_inl, Sum.elim_inr]

def w274266 [Val] (w196953 : Frame) (𝓛 : w412838) (E : (𝓛.w102026 → F) → w654877) (h i₁ k₁ c m i₂ r : ℕ) (p : w926654) : Prop :=
  ∃ mid : (v188849 𝓛.T → 𝓛.w775528 → F) → w654877,
    w379601 w196953 h i₁ k₁ c (fun z (_ _ : Unit) => 𝓛.v382616 (w174206 E) z) (fun z _ _ => mid z) ∧
    (∀ x, w225675 w196953.D (mid x) ≤ 2 ^ (m * 2 ^ 𝓛.T) ∧ w988864 0 (i₁ + k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i + p.f670928 ≤ r → Box w196953 h i p mid

theorem w307489 [Val] {w196953 : Frame} {𝓛 : w412838} {E : (𝓛.w102026 → F) → w654877} [Fintype κ] {g : (v188849 𝓛.T → κ → F) → w654877}
    {h i₁ c i₂ r : ℕ} {p q : w926654} (H : v930451 w196953 i₁ c p (𝓛.v382616 (w174206 E)) g) (hg : ∀ x, w849728 (g x))
    (hi : i₁ + p.f670928 ≤ i₂) (B : ∀ i, i₂ ≤ i → i + q.f670928 ≤ r → Box w196953 h i q g) :
    w274266 w196953 𝓛 E h i₁ p.f670928 c (p.S + p.cm) i₂ r (q + ⟨0, p.S + p.cm, p.s + p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, ρ, hA, hL, hn, hr, hR⟩ := H
  refine ⟨_, hR h, fun x => ⟨(w645316 _ _).trans (w454059 hA fun u => ?_), w988864.v078602 fun u _ => ?_⟩,
    fun i h1 h2 => ?_⟩
  · exact w162205.trans ((mul_le_of_le_one_right (w603083 _ _) (hg _).w847700).trans (hn _).1)
  · exact (hn _).2.mul (hg _).f670928
  let own (x : (𝓛.w775528 ⊕ Bool × Empty) ⊕ A → F) (j : 𝓛.w775528 ⊕ A) : F := x (j.map .inl id)
  have w539232 z a b u g : own (Sum.elim (v769418 (T := 𝓛.T) z a b g) u) = Sum.elim (z g) u := by ext (j | j) <;> rfl
  refine (Box.v239660 (S := Empty) (e := 0) (m := p.cm) (fun x => L fun g => own (x g)) (fun x => ρ (own x))
    (fun j => (hr j).w876644 _) (hL.w876644 _) (fun x => ⟨(hn _).1, (hn _).2.mono le_rfl (hi.trans h1)⟩)
    (fun c _ => (w379601.v419109 _).congr (fun z a b => ?_) fun _ _ _ => rfl)
    (B i h1 h2)).w856803 (Nat.zero_add _) ⟨(Nat.zero_add _).le, ?_, ?_, ?_, ?_⟩
  · simp only [w539232, w147641 (Subsingleton.elim a b), mul_one]
  · show p.cm + card A + q.cm ≤ q.cm + (p.S + p.cm)
    omega
  · show p.s + card A + q.s ≤ q.s + (p.s + p.S)
    omega
  · exact (add_comm _ _).le
  · show card Empty + q.S ≤ q.S + 0
    simp

lemma w350669 {Q w102026 : Type} [Fintype Q] {t : ℕ} (E : (w102026 → F) → w654877) :
    w777142 0 0 0 (w174206 (T := T) (J := Q × v188849 t) E)
      (w174206 (J := Q) fun x : v188849 t × w102026 → F => ∏ g, E fun k => x (g, k)) := by
  convert w777142.comp (T := T) (g := w174206 (J := Q) fun x : v188849 t × w102026 → F => ∏ g, E fun k => x (g, k))
    (fun (x : (Q × v188849 t) × w102026 → F) p => x ((p.1, p.2.1), p.2.2)) (fun _ => .v910903 _) using 2 with x
  simp only [w174206, Fintype.prod_prod_type]

end
end w357961.v810778
