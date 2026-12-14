module

public import P.M29512

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure w441728 where
  W : Type
  [w674330 : Fintype W] [w399631 : Zero W]
  w588642 : ℕ → ∀ Λ : Type, ((Λ → W) → w654877) → Prop
  w876644 : ∀ {i Λ Λ' f}, w588642 i Λ f → ∀ r : Λ → Option Λ', w588642 i Λ' fun a => f fun j => (r j).elim 0 a
  eq : ∀ {i Λ} (j k : Λ), w588642 i Λ fun a => v777704 (a j = a k)
  w220534 : ∀ {i Λ} (c : w654877), c = 0 ∨ c = 1 → w588642 i Λ fun _ => c
  mono : ∀ {i i' Λ f}, i ≤ i' → w588642 i Λ f → w588642 i' Λ f
  D : ℕ
  w097175 : ℕ
  lw : ℕ
  f670928 : ∀ {i Λ f}, w588642 i Λ f → ∀ a, w988864 0 i (f a)
  w225675 : ∀ {i Λ f}, w588642 i Λ f → ∀ a, w225675 D (f a) ≤ 2 ^ w097175
  card : card W ≤ 2 ^ lw
attribute [instance] w441728.w674330 w441728.w399631
abbrev w441728.at (𝓕 : w441728) (i : ℕ) : w614186 := ⟨𝓕.W, 𝓕.w588642 i, 𝓕.w876644, 𝓕.eq, 𝓕.w220534⟩

structure w892357 where
  𝓕 : w441728
  w435135 : Type
  [fin : Fintype w435135]
  z : ℕ
  [hz : Fact (2 ≤ z)]
  Γ : v479324 (Fin z) z
  P : w110169
  p : w049791
  k : ℕ
  km : ℕ
  σ₁ : ℕ
  nb : ℕ
  f : (w435135 → 𝓕.W) → w654877
attribute [instance] w892357.hz w892357.fin
abbrev w892357.w020218 (𝒜 : w892357) : w614186 := 𝒜.𝓕.at (𝒜.P.i₀ + 𝒜.k)
abbrev w892357.W (𝒜 : w892357) := 𝒜.𝓕.W
abbrev w892357.w588642 (𝒜 : w892357) := 𝒜.𝓕.w588642 (𝒜.P.i₀ + 𝒜.k)
abbrev w892357.up (𝒜 : w892357) (c : ℕ) : w892357 := { 𝒜 with Γ := 𝒜.Γ.up c }
abbrev w892357.next (𝒜 : w892357) (e : ℕ) : w892357 := { 𝒜 with k := 𝒜.k + e }
def w892357.v364617 (𝒜 : w892357) : Prop := 𝒜.𝓕.D = 𝒜.P.w196953.D ∧ 𝒜.P.w196953.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.km) 𝒜.P.h ∧
  𝒜.P.c + 𝒜.P.Q * 𝒜.nb * (𝒜.𝓕.lw + 𝒜.𝓕.w097175 + 𝒜.p.m + 3) + 𝒜.P.w196953.s ≤ 𝒜.P.h ∧ 𝒜.p.w077896 𝒜.P.h (𝒜.P.Q *
      𝒜.nb) 𝒜.P.σ
def w767388 {R : Type} [Fintype R] (σ₁ : ℕ) (w501155 : R → Option (ℕ × Bool)) (κ : R → F) : Prop := ∀ j,
    w361913 w501155 κ j ≤ σ₁

variable {𝒜 : w892357} {X X' R R' Λ : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype
    Λ]
  {c c' N N' : ℕ}

def v568754 (𝒜 : w892357) (c N : ℕ) (w161820 : (R → F) → Prop) (V : (R → F) → (𝒜.w435135 → 𝒜.W) → w654877)
    (w528174 : (R → F) → (X → Λ → 𝒜.W) → w654877) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (st : X → Λ → (R → F) → Option (Option 𝒜.w435135))
    (op : X → C → (R → F) → (Λ → 𝒜.W) → w654877), card Λ ≤ 𝒜.Γ.v115716 c ∧ card C ≤ 𝒜.Γ.v115716 c ∧
    (∀ v i, w634662 𝒜.Γ c (st v i)) ∧ (∀ v j, w634662 𝒜.Γ c (op v j)) ∧ (∀ v j κ, 𝒜.w588642 _ (op v j κ)) ∧
    (∀ κ, w161820 κ → ∑ v, (o097893 (st v · κ ≠ none) + o097893 (op v · κ ≠ 1)) ≤ N) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some o)) ∧
    ∀ κ x, V κ x = ∑ a : X → Λ → 𝒜.W,
      (∏ v, v777704 (∀ i, v795985 x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * w528174 κ a

variable {w528174 : (R → F) → (X → Λ → 𝒜.W) → w654877} {w161820 : (R → F) → Prop} {V : (R → F) → (𝒜.w435135 → 𝒜.W) → w654877}
lemma v568754.mono (h : v568754 𝒜 c N w161820 V w528174) (hc : c ≤ c') (hN : N ≤ N') : v568754 𝒜 c' N' w161820 V w528174 := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, w911673, h7⟩ := h
  exact ⟨C, _, st, op, h1.trans (w881320 hc), h2.trans (w881320 hc), fun v i => (h3 v i).mono hc,
    fun v j => (h4 v j).mono hc, h5, fun κ hκ => (w911673 κ hκ).trans hN, h7⟩
lemma v568754.up (h : v568754 𝒜 c N w161820 V w528174) : v568754 (𝒜.up c) 0 N w161820 V w528174 := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, _, st, op, h1.trans (by simp [v479324.up, v479324.v115716]), h2.trans (by simp [v479324.up, v479324.v115716]),
      fun v i => (h3 v i).up, fun v j => (h4 v j).up, h5⟩
lemma v568754.congr (h : v568754 𝒜 c N w161820 V w528174) {w054641} (e : ∀ ω a, w054641 ω a = w528174 ω a) : v568754 𝒜 c N w161820 V w054641 := by
  exact funext₂ e ▸ h
lemma w767388.v088443 {σ₁ : ℕ} {w501155 : R → Option (ℕ × Bool)} {w980239 : R' → Option (ℕ × Bool)} {ω : R ⊕ R' →
    F}
    (h : w767388 σ₁ (Sum.elim w501155 w980239) ω) : w767388 σ₁ w501155 fun r => ω (.inl r) := by
  exact fun j => le_trans (by
    unfold w361913; exact card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr)
        Sum.inl_injective.injOn) (h j)
lemma w767388.v665726 (σ₁ : ℕ) (w501155 : R → Option (ℕ × Bool)) : w767388 σ₁ w501155 0 := by
  intro j; simp [w361913]

private lemma w279663 {𝓕 : w441728} {i : ℕ} {C : Type} [Fintype C] (t : X → Prop) (q : Prop)
    (op : X → C → (Λ → 𝓕.W) → w654877) (h : ∀ v j, 𝓕.w588642 i _ (op v j)) (a : X → Λ → 𝓕.W) :
    w225675 𝓕.D ((∏ v, v777704 (t v) * ∏ j, op v j (a v)) * v777704 q) ≤ 2 ^ (card X * card C * 𝓕.w097175) := by
  have hp : ∀ {ι : Type} [Fintype ι] (f : ι → w654877) (b : ℝ), (∀ i, w225675 𝓕.D (f i) ≤ b) →
      w225675 𝓕.D (∏ i, f i) ≤ b ^ card ι := fun f b h =>
    (w493967 _ _).trans ((prod_le_prod₀ (fun i _ => w603083 _ _) fun i _ => h i).trans_eq
        (by simp))
  rw [pow_mul', pow_mul']
  refine w162205.trans ((mul_le_of_le_one_right (w603083 _ _) (w345654 q)).trans ?_)
  exact hp _ _ fun v => w162205.trans ((mul_le_of_le_one_left (w603083 _ _) (w345654
      _)).trans
    (hp _ _ fun j => 𝓕.w225675 (h v j) (a v)))

private lemma w016968 (𝓕 : w441728) :
    card (R → F) * card (X → Λ → 𝓕.W) ≤ 2 ^ (card R + card X * card Λ * 𝓕.lw) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, pow_add]
  refine Nat.mul_le_mul (by simp) ?_
  calc (card 𝓕.W ^ card Λ) ^ card X ≤ ((2 ^ 𝓕.lw) ^ card Λ) ^ card X := by gcongr; exact 𝓕.card
    _ = _ := by rw [← pow_mul, ← pow_mul]; ring

theorem v568754.v791119 {U B : Type} [Fintype U] [Fintype B] {w501155 : R → Option (ℕ × Bool)} (ok : 𝒜.v364617) (hk
    : 𝒜.k < 𝒜.km)
    (hR : v162585 𝒜.P 𝒜.k 𝒜.f w501155 V) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (I : (R → F) → (X → Λ → 𝒜.W)
        → U → Prop)
    (g : (R → F) → (X → Λ → 𝒜.W) → U → w599270 → w654877) (g' : (R → F) → (X → Λ → 𝒜.W) → U → (Bool ⊕ B → F)
        → w654877)
    (hg : ∀ κ a u, w279396 𝒜.P.w196953.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (I κ a u) (g κ a u))
    (hg' : ∀ κ a u s, g κ a u s = ∑ b : Bool ⊕ B → F, v777704 (∀ c, b (.inl c) = v777704 (s = some c)) * g'
        κ a u b)
    (hz : ∀ κ a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ a u b = 0)
    (h1 : card R ≤ 𝒜.nb) (h2 : card X * 𝒜.Γ.v115716 c ≤ 𝒜.nb) (h3 : card U ≤ 𝒜.nb)
    (h : v568754 𝒜 c N (w767388 𝒜.σ₁ w501155) V fun κ a => v777704 (q κ a) * ∏ u, v777704 (I κ a u)) :
    ∃ V', v162585 𝒜.P (𝒜.k + 1) (R := R ⊕ U × (Bool ⊕ B)) 𝒜.f
        (Sum.elim w501155 fun r => r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none) V' ∧
      v568754 (𝒜.next 1) c N (w767388 𝒜.σ₁ (Sum.elim w501155 fun r : U × (Bool ⊕ B) =>
        r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none)) V'
        fun ω a => v777704 (q (fun r => ω (.inl r)) a) * ∏ u, g' (fun r => ω (.inl r)) a u fun b => ω
            (.inr (u, b)) := by
  obtain ⟨C, _, st, op, w860464, h2', w977972, w110434, h5, w911673, h7, w376869⟩ := h
  refine ⟨_, hR.v791119 (m := 𝒜.nb * (1 + 𝒜.𝓕.lw + 𝒜.𝓕.w097175)) (ok.2.1.v121055 le_rfl (by omega) (by omega))
    (fun κ x a => (∏ v, v777704 (∀ i, v795985 x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * v777704 (q κ a))
    (fun κ _ => I κ) (fun κ _ => g κ) (fun κ _ => g' κ)
    (fun κ x => by simp only [w376869, mul_assoc])
    (fun κ x a => (w988864.v227210 fun v _ => (w849728.v777704 _).f670928.mul (w988864.v227210 fun j _ => 𝒜.𝓕.f670928 (h5 v j κ) (a
        v))).mul
      (w849728.v777704 _).f670928) (fun x => ?_) (fun κ _ => hg κ) (fun κ _ => hg' κ) (fun κ _ => hz κ) h3
    (le_of_eq_of_le (by ring) ok.2.2.1) ok.2.2.2, C, _, fun v i ω => st v i fun r => ω (.inl r),
    fun v j ω => op v j fun r => ω (.inl r), w860464, h2', fun v i => v129527.comp (w977972 v i) Sum.inl,
    fun v j => v129527.comp (w110434 v j) Sum.inl, fun v j κ => 𝒜.𝓕.mono (Nat.le_succ _) (h5 v j _),
    fun κ hκ => w911673 _ hκ.v088443, fun κ o => h7 _ o, fun ω x => by simp only [mul_assoc]⟩
  rw [← ok.1]
  refine (sum_le_sum fun κ _ => sum_le_sum fun a _ =>
    w279663 _ _ (fun v j => op v j κ) (fun v j => h5 v j κ) a).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (c := (2 : ℝ) ^ (card R + card X * card Λ * 𝒜.𝓕.lw))
    (by exact_mod_cast w016968 𝒜.𝓕) (by positivity)).trans ?_
  rw [← pow_add]
  refine pow_le_pow_right₀ one_le_two ?_
  have := Nat.add_le_add (Nat.add_le_add h1 (Nat.mul_le_mul_right 𝒜.𝓕.lw ((Nat.mul_le_mul_left _
      w860464).trans h2)))
    (Nat.mul_le_mul_right 𝒜.𝓕.w097175 ((Nat.mul_le_mul_left _ h2').trans h2))
  linarith

lemma w388438 {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) : o097893 p = ∑ a, o097893 fun b => p
    (a, b) := by
  simp only [w088442, Fintype.sum_prod_type]
lemma w795530 {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) :
    o097893 p = o097893 (fun a => p (.inl a)) + o097893 fun b => p (.inr b) := by
  simp only [w088442, Fintype.sum_sum_type]
lemma w623061 {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : o097893 p ≤ o097893 q := by
  exact w280887 id fun a ha => ⟨a, h a ha, rfl⟩

lemma w031609 {Y S U : Type} [Fintype Y] [Fintype S] [Fintype U] {W : Type} [Fintype W] [Inhabited W]
    (d : W)
    (pl : Y → X × S) (hi : pl.Injective) (T : Y → (U → W) → w654877) (T' : X × S → (U → W) → w654877)
    (h1 : ∀ y, T' (pl y) = T y) (h2 : ∀ s, (¬ ∃ y, pl y = s) → ∀ w, T' s w = v777704 (∀ u, w u = d))
    (G : (Y → U → W) → w654877) : ∑ a : Y → U → W, (∏ y, T y (a y)) * G a = ∑ a : X → S × U → W,
      (∏ x, ∏ s, T' (x, s) fun u => a x (s, u)) * G fun y u => a (pl y).1 ((pl y).2, u) := by
  conv_rhs => rw [w647255]
  rw [← w605539 (fun _ => d) pl hi]
  refine Fintype.sum_congr _ _ fun b => ?_
  show _ = (∏ x, ∏ s, T' (x, s) (b (x, s))) * G fun y => b (pl y)
  rw [← Fintype.prod_prod_type', Fintype.prod_of_injective pl hi (fun y => T y (b (pl y)))
    (fun p => if ∃ y, pl y = p then T' p (b p) else 1) (fun p hp => if_neg hp)
    fun y => by rw [if_pos ⟨y, rfl⟩, h1], ← w781523, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine Fintype.prod_congr _ _ fun p => ?_
  by_cases hp : ∃ y, pl y = p
  · simp [hp]
  · simp [hp, h2 p hp, funext_iff]
lemma w304041 {Y S : Type} [Fintype Y] [Fintype S] (pl : Y → X × S) (hi : pl.Injective) (m : Y → ℕ)
    (m' : X → S → ℕ) (h1 : ∀ y, m' (pl y).1 (pl y).2 ≤ m y) (h2 : ∀ x s, (¬ ∃ y, pl y = (x, s)) →
        m' x s = 0) :
    ∑ x, ∑ s, m' x s ≤ ∑ y, m y := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective pl hi (fun y => m' (pl y).1 (pl y).2) (fun p => m' p.1 p.2)
    (fun p hp => h2 _ _ fun ⟨y, e⟩ => hp ⟨y, e⟩) fun _ => rfl).symm.trans_le ?_
  exact sum_le_sum fun y _ => h1 y

lemma v568754.v485645 {S : Type} [Fintype S] (h : v568754 𝒜 c N w161820 V w528174) (pl : (R → F) → X → X' × S)
    (cand : X' × S → X) (hc : ∀ ω x, cand (pl ω x) = x) (ho : ∀ y, w300739 𝒜.Γ c' fun ω => pl ω (cand y)
        = y) :
    v568754 𝒜 (card S + c + 2 * c' + 414) N w161820 V fun ω (a : X' → S × Λ → 𝒜.W) =>
      w528174 ω fun x l => a (pl ω x).1 ((pl ω x).2, l) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, w911673, h7, w376869⟩ := h
  have hi : ∀ ω, (pl ω).Injective := fun ω a b e => by rw [← hc ω a, e, hc]
  haveI : Inhabited 𝒜.W := ⟨0⟩
  refine ⟨S × C, inferInstance, fun v p ω => @ite _ (pl ω (cand (v, p.1)) = (v, p.1))
      (Classical.propDecidable _)
      (st (cand (v, p.1)) p.2 ω) none,
    fun v p ω => @ite _ (pl ω (cand (v, p.1)) = (v, p.1)) (Classical.propDecidable _)
      (fun b : S × Λ → 𝒜.W => op (cand (v, p.1)) p.2 ω fun l => b (p.1, l)) fun _ => 1, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_⟩
  · exact (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul_left _ h1).trans ((w064912 _).trans (w881320
      (by omega))))
  · exact (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul_left _ h2).trans ((w064912 _).trans (w881320
      (by omega))))
  · exact fun v p => ((h3 (cand (v, p.1)) p.2).v947633 (ho (v, p.1)) id none).mono (by omega)
  · exact fun v p => ((h4 (cand (v, p.1)) p.2).v947633 (ho (v, p.1))
      (fun f (b : S × Λ → 𝒜.W) => f fun l => b (p.1, l)) fun _ => 1).mono (by omega)
  · intro v p κ; dsimp only; split_ifs
    exacts [𝒜.𝓕.w876644 (h5 (cand (v, p.1)) p.2 κ) fun l => some (p.1, l), 𝒜.𝓕.w220534 1 (Or.inr rfl)]
  · intro κ hκ
    simp only [w388438, ← sum_add_distrib]
    refine (w304041 (pl κ) (hi κ) (fun y => o097893 (st y · κ ≠ none) + o097893 (op y · κ ≠ 1)) _ (fun y =>
        ?_)
      fun x s hn => ?_).trans (w911673 κ hκ)
    · simp only [Prod.mk.eta, hc, if_true]
      exact Nat.add_le_add le_rfl (w623061 fun j hj e => hj (by rw [e]; rfl))
    · simp [show ¬ pl κ (cand (x, s)) = (x, s) from fun e => hn ⟨_, e⟩, funext_iff]
  · intro κ o
    obtain ⟨⟨x, l⟩, e, u⟩ := h7 κ o
    refine ⟨((pl κ x).1, (pl κ x).2, l), by simp [hc, e], fun ⟨x', s, l'⟩ e' => ?_⟩
    by_cases hx : pl κ (cand (x', s)) = (x', s)
    · cases u (cand (x', s), l') (by simpa [hx] using e'); rw [hx]
    · simp [hx] at e'
  · intro κ x
    refine (w376869 κ x).trans ((w031609 (0 : 𝒜.W) (pl κ) (hi κ)
      (fun v w => v777704 (∀ i, v795985 x (st v i κ) (w i)) * ∏ j, op v j κ w)
      (fun p w => if pl κ (cand p) = p then v777704 (∀ i, v795985 x (st (cand p) i κ) (w i)) * ∏ j, op
          (cand p) j κ w
        else v777704 (∀ u, w u = 0)) (fun y => by simp [hc]) (fun p hp w => if_neg fun e => hp ⟨_, e⟩)
      (w528174 κ)).trans ?_)
    refine Fintype.sum_congr _ _ fun a => congrArg (· * _) (Fintype.prod_congr _ _ fun v => ?_)
    simp only [Prod.forall, Fintype.prod_prod_type]
    conv_rhs => rw [← w781523, ← prod_mul_distrib]
    refine Fintype.prod_congr _ _ fun s => ?_
    by_cases hs : pl κ (cand (v, s)) = (v, s) <;> simp [hs, v795985]

variable {Q w309906 w657451 P : Type} [Fintype Q] [Fintype w309906] [Fintype w657451] [Fintype P] {en : P → Bool → w657451}
    {c₁ c₂ : ℕ}
def w236419 {𝓦 : w614186} {Λ U C : Type} [Fintype U] [Fintype C] (N : ℕ) (g : (w657451 → Λ → 𝓦.W) → w654877)
    (g' : (w657451 → Λ ⊕ U → 𝓦.W) → Prop) (lv : w657451 → U → Prop) (op : w657451 → C → (Λ ⊕ U → 𝓦.W) → w654877) : Prop
        :=
  (∀ v c, 𝓦.w588642 _ (op v c)) ∧ ∑ v, (o097893 (lv v) + o097893 (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : w657451 → U → 𝓦.W, (∏ v, v777704 (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * v777704 (g' fun v => Sum.elim (x v) (y v))
lemma v568754.w172888 {U C' : Type} [Fintype U] [Fintype C'] (hU : w943200 𝒜.z c₂ U) (hC : w943200 𝒜.z c₂ C')
    (w326395 : Q → w657451 → w309906 → X) (w573381 : ∀ q v, (w326395 q v).Injective)
    {g : Q → w309906 → (R → F) → (w657451 → Λ → 𝒜.W) → w654877} {g' : Q → w309906 → (R → F) → (w657451 → Λ ⊕ U → 𝒜.W) → Prop}
    {m : Q → w309906 → (R → F) → ℕ}
    {lv : Q → w309906 → (R → F) → w657451 → U → Prop} {op' : Q → w309906 → (R → F) → w657451 → C' → (Λ ⊕ U → 𝒜.W) → w654877}
    (w802905 : ∀ q o v u, w300739 𝒜.Γ c₁ (lv q o · v u)) (w538570 : ∀ q o v u, w300739 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, w236419 (𝓦 := 𝒜.w020218) (m q o ω) (g q o ω) (g' q o ω) (lv q o ω) (op' q o ω))
    (hm : ∀ ω, w161820 ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : v568754 𝒜 c N w161820 V fun ω a => w528174 ω a * ∏ q, ∏ o, g q o ω fun v => a (w326395 q v o)) :
    v568754 𝒜 (c + card (Q × w657451) + c₁ + c₂ + 2) (N + N') w161820 V
      fun ω (a : X → Λ ⊕ (Q × w657451) × U → 𝒜.W) => w528174 ω (fun x l => a x (.inl l)) *
        v777704 (∀ q o, g' q o ω fun v l => a (w326395 q v o) (l.map id ((q, v), ·))) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, w911673, h7, w376869⟩ := h
  obtain ⟨pl, hp⟩ : ∃ pl : (Q × w309906) × w657451 → X × (Q × w657451), ∀ y, pl y = (w326395 y.1.1 y.2 y.1.2, y.1.1,
      y.2) :=
    ⟨_, fun _ => rfl⟩
  have hi : pl.Injective := by
    rintro ⟨⟨q, o⟩, v⟩ ⟨⟨q', o'⟩, v'⟩ e
    simp only [hp, Prod.mk.injEq] at e
    obtain ⟨e1, rfl, rfl⟩ := e
    rw [w573381 q v e1]
  let w847927 := Function.extend pl (fun y u ω => lv y.1.1 y.1.2 ω y.2 u) fun _ _ _ => False
  let w413709 := Function.extend pl (fun y j ω => op' y.1.1 y.1.2 ω y.2 j) fun _ _ _ _ => 1
  have hL : ∀ p, (∀ u, w300739 𝒜.Γ c₁ (w847927 p u)) ∧ (∀ j, w300739 𝒜.Γ c₁ (w413709 p j)) ∧ ∀ j ω, 𝒜.w588642 _ (w413709 p j
      ω) := by
    intro p; by_cases hp' : ∃ y, pl y = p
    · obtain ⟨y, rfl⟩ := hp'; simp only [w847927, w413709, hi.extend_apply]
      exact ⟨w802905 _ _ _, w538570 _ _ _, fun j ω => (hg _ _ ω).1 _ j⟩
    · simp only [w847927, w413709, Function.extend_apply' _ _ _ hp']
      exact ⟨fun _ => w300739.const _, fun _ => w300739.const _, fun _ _ => 𝒜.𝓕.w220534 1 (Or.inr rfl)⟩
  have hc1 : ∀ (A B : Type) [Fintype A] [Fintype B], card A ≤ 𝒜.Γ.v115716 c → w943200 𝒜.z c₂ B →
      card (A ⊕ (Q × w657451) × B) ≤ 𝒜.Γ.v115716 (c + card (Q × w657451) + c₁ + c₂ + 2) := fun A B _ _ hA hB =>
    Fintype.card_sum.trans_le ((w215399 hA (le_trans ((w943200.w220534 (Q × w657451)).v227210 hB) w016631)).trans (w881320 (by
        omega)))
  refine ⟨C ⊕ (Q × w657451) × C', inferInstance,
    fun x => Sum.elim (st x) fun p ω => if w847927 (x, p.1) p.2 ω then some none else none,
    fun x => Sum.elim (fun j ω b => op x j ω fun l => b (.inl l))
      fun p ω b => w413709 (x, p.1) p.2 ω fun l => b (l.map id (p.1, ·)),
    hc1 _ _ h1 hU, hc1 _ _ h2 hC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x (l | p)
    · exact (h3 x l).mono (by omega)
    · exact (((hL _).1 p.2).map fun b => if b then some none else none).w138154.mono
        (by omega)
  · rintro x (j | p)
    · exact w634662.mono (v129527.map (h4 x j) fun f (b : Λ ⊕ (Q × w657451) × U → 𝒜.W) => f fun l => b (.inl l))
        (by omega)
    · exact (((hL _).2.1 p.2).map fun f (b : Λ ⊕ (Q × w657451) × U → 𝒜.W) =>
        f fun l => b (l.map id (p.1, ·))).w138154.mono (by omega)
  · rintro x (j | p) κ
    · exact 𝒜.𝓕.w876644 (h5 x j κ) fun l => some (Sum.inl l)
    · exact 𝒜.𝓕.w876644 ((hL _).2.2 p.2 κ) fun l => some (l.map id (p.1, ·))
  · intro κ hκ
    refine (sum_le_sum fun x _ => (?_ : _ ≤ (o097893 (st x · κ ≠ none) + o097893 (op x · κ ≠ 1)) +
      ∑ w827376, (o097893 (w847927 (x, w827376) · κ) + o097893 (w413709 (x, w827376) · κ ≠ 1)))).trans ?_
    · simp only [w795530, w388438, Sum.elim_inl, Sum.elim_inr, ne_eq, ite_eq_right_iff,
        reduceCtorEq, imp_false,
        not_not, sum_add_distrib]
      rw [add_add_add_comm]
      gcongr <;> exact w623061 fun j hj e => hj (by rw [e]; rfl)
    · refine sum_add_distrib.le.trans (Nat.add_le_add (w911673 κ hκ) ((w304041 pl hi
        (fun y => o097893 (lv y.1.1 y.1.2 κ y.2) + o097893 (op' y.1.1 y.1.2 κ y.2 · ≠ 1)) _ (fun y => ?_)
        fun x s hs => ?_).trans ?_))
      · simp only [Prod.mk.eta, w847927, w413709, hi.extend_apply, le_refl]
      · simp [w847927, w413709, Function.extend_apply' _ _ _ hs, funext_iff]
      · simp only [Fintype.sum_prod_type]
        exact (sum_le_sum fun q _ => sum_le_sum fun o _ => (hg q o κ).2.1).trans (hm κ hκ)
  · intro κ o
    obtain ⟨⟨x, l⟩, e, u⟩ := h7 κ o
    refine ⟨(x, .inl l), e, ?_⟩
    rintro ⟨x', l' | p⟩ e'
    · cases u (x', l') e'; rfl
    · by_cases hc : w847927 (x', p.1) p.2 κ <;> simp [hc] at e'
  · intro κ x
    have hS : ∀ P (w : 𝒜.W), v795985 x (if P then some none else none) w = (¬ P → w = 0) := fun P w =>
        by
      by_cases hP : P <;> simp [v795985, hP]
    have hsplit : ∀ w523590 : (X → Λ ⊕ (Q × w657451) × U → 𝒜.W) → w654877, ∑ a', w523590 a' =
        ∑ a : X → _, ∑ b : X → _, w523590 fun x => Sum.elim (a x) (b x) := fun w523590 => by
      rw [← Fintype.sum_prod_type']
      exact (((Equiv.piCongrRight fun _ => Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)).symm.sum_comp w523590).symm
    haveI : Inhabited 𝒜.W := ⟨0⟩
    rw [w376869 κ x, hsplit]
    refine Fintype.sum_congr _ _ fun a => ?_
    beta_reduce
    rw [← Fintype.prod_prod_type' (f := fun q o => g q o κ fun v => a (w326395 q v o))]
    simp only [(hg _ _ κ).2.2]
    rw [← w763400, ← w058609 (A := Q × w309906) (B := w657451), mul_sum, mul_sum]
    refine (Fintype.sum_congr _ _ fun Z => ?_).trans ((w031609 0 pl hi
      (fun y w => v777704 (∀ u, ¬ lv y.1.1 y.1.2 κ y.2 u → w u = 0) *
        ∏ j, op' y.1.1 y.1.2 κ y.2 j (Sum.elim (a (w326395 y.1.1 y.2 y.1.2)) w))
      (fun p w => v777704 (∀ u, ¬ w847927 p u κ → w u = 0) * ∏ j, w413709 p j κ (Sum.elim (a p.1) w))
      (fun y => funext fun w => by simp only [w847927, w413709, hi.extend_apply]; simp only [hp])
      (fun p hp' w => by simp [w847927, w413709, Function.extend_apply' _ _ _ hp'])
      fun Z => (∏ v, v777704 (∀ i, v795985 x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * (w528174 κ a *
        ∏ w397086 : Q × w309906, v777704 (g' w397086.1 w397086.2 κ fun v => Sum.elim (a (w326395 w397086.1 v w397086.2)) (Z (w397086,
            v))))).trans
      (Fintype.sum_congr _ _ fun b => ?_))
    · simp only [Fintype.prod_prod_type, prod_mul_distrib]; ring
    · simp only [hp, hS, Fintype.prod_sum_type, Fintype.prod_prod_type, Sum.forall, Prod.forall,
        Sum.elim_inl, Sum.elim_inr, Sum.elim_map, Function.comp_def, id_eq, ← w123454, ← w781523,
        prod_mul_distrib]
      ring

lemma v568754.w120991 {U C' : Type} [Fintype U] [Fintype C'] (hU : w943200 𝒜.z c₂ U) (hC : w943200 𝒜.z c₂ C')
    (w326395 : Q → w657451 → w309906 → X) (w573381 : ∀ q v, (w326395 q v).Injective) (cl : P × Fin 𝒜.z → U)
    {g : Q → w309906 → (R → F) → (w657451 → Λ → 𝒜.W) → w654877} {ld : Q → w309906 → (R → F) → P → ℕ} {m : Q → w309906 → (R →
        F) → ℕ}
    {lv : Q → w309906 → (R → F) → w657451 → U → Prop} {op' : Q → w309906 → (R → F) → w657451 → C' → (Λ ⊕ U → 𝒜.W) → w654877}
    (w802905 : ∀ q o v u, w300739 𝒜.Γ c₁ (lv q o · v u)) (w538570 : ∀ q o v u, w300739 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, w197049 (𝓦 := 𝒜.w020218) (m q o ω) en (ld q o ω) (g q o ω) cl (lv q o ω) (op' q o ω))
    (hm : ∀ ω, w161820 ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : v568754 𝒜 c N w161820 V fun ω a => w528174 ω a * ∏ q, ∏ o, g q o ω fun v => a (w326395 q v o)) :
    v568754 𝒜 (c + card (Q × w657451) + c₁ + c₂ + 2) (N + N') w161820 V
      fun ω (a : X → Λ ⊕ (Q × w657451) × U → 𝒜.W) => w528174 ω (fun x l => a x (.inl l)) *
        v777704 (∀ q o, w265480 en (ld q o ω) fun v s => a (w326395 q v o) (.inr ((q, v), cl s))) := by
  exact v568754.w172888 (g' := fun q o ω y => w265480 en (ld q o ω) fun v s => y v (.inr (cl s))) hU hC w326395 w573381 w802905
      w538570 hg hm h

lemma v568754.rw {T : Type} (w326395 : Q → w657451 → w309906 → X) (w573381 : ∀ q v, (w326395 q v).Injective)
    {ν : Q → w309906 → (R → F) → T} (hν : ∀ q o, w300739 𝒜.Γ c₁ (ν q o))
    (g : Q → T → (w657451 → Λ → 𝒜.W) → w654877) (ld : Q → T → P → ℕ) (m : Q → T → ℕ)
    (hg : ∀ q o ω, (∀ p, ld q (ν q o ω) p ≤ 𝒜.z) ∧ m q (ν q o ω) ≤ 𝒜.z ∧
      w765278 (𝓦 := 𝒜.w020218) (m q (ν q o ω)) en (ld q (ν q o ω)) (g q (ν q o ω)))
    (hm : ∀ ω, w161820 ω → ∑ q, ∑ o, m q (ν q o ω) ≤ N')
    (h : v568754 𝒜 c N w161820 V fun ω a => w528174 ω a * ∏ q, ∏ o, g q (ν q o ω) fun v => a (w326395 q v o)) :
    v568754 𝒜 (c + card (Q × w657451) + c₁ + card P + 5) (N + card w657451 * N') w161820 V
      fun ω (a : X → Λ ⊕ (Q × w657451) × (P × Fin 𝒜.z ⊕ Fin 𝒜.z) → 𝒜.W) => w528174 ω (fun x l => a x (.inl
          l)) *
        v777704 (∀ q o, w265480 en (ld q (ν q o ω)) fun v s => a (w326395 q v o) (.inr ((q, v), .inl s))) := by
  have key : ∀ q t, ∃ lv op, (∃ o ω, ν q o ω = t) → w197049 (𝓦 := 𝒜.w020218) (C := Fin 𝒜.z) (card w657451 * m q
      t) en
      (ld q t) (g q t) (Sum.inl (β := Fin 𝒜.z)) lv op := fun q t => by
    by_cases hex : ∃ o ω, ν q o ω = t
    · obtain ⟨o, ω, rfl⟩ := hex
      exact (w765278.v651521 (hg q o ω).2.2 (hg q o ω).1 (hg q o ω).2.1).imp fun _ => .imp fun _ h _ => h
    · exact ⟨fun _ _ => False, fun _ _ _ => 1, fun h => (hex h).elim⟩
  choose w249175 w321484 w820497 using key
  refine (v568754.w120991 (((w943200.w220534 P).v227210 w943200.fin).v078602 w943200.fin) (w943200.fin.mono (by omega)) w326395 w573381 Sum.inl
    (fun q o v u => (hν q o).map fun t => w249175 q t v u) (fun q o v u => (hν q o).map fun t => w321484 q t
        v u)
    (fun q o ω => w820497 q _ ⟨o, ω, rfl⟩) (fun ω hω => ?_) h).mono (by omega) le_rfl
  simp only [← mul_sum]; exact Nat.mul_le_mul_left _ (hm ω hω)
end
end w357961.v810778.v900361
