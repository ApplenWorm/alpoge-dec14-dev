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
  𝒜.P.c + 𝒜.P.Q * 𝒜.nb * (𝒜.𝓕.lw + 𝒜.𝓕.w097175 + 𝒜.p.m + 3) + 𝒜.P.w196953.s ≤ 𝒜.P.h ∧ 𝒜.p.w077896 𝒜.P.h (𝒜.P.Q * 𝒜.nb) 𝒜.P.σ
def w767388 {R : Type} [Fintype R] (σ₁ : ℕ) (w501155 : R → Option (ℕ × Bool)) (κ : R → F) : Prop := ∀ j, w361913 w501155 κ j ≤ σ₁

variable {𝒜 : w892357} {X X' R R' Λ : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ]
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
    fun v i => (h4 v i).mono hc, h5, fun κ hκ => (w911673 κ hκ).trans hN, h7⟩
lemma v568754.up (h : v568754 𝒜 c N w161820 V w528174) : v568754 (𝒜.up c) 0 N w161820 V w528174 := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, _, st, op, h1.trans (by simp [v479324.up, v479324.v115716]), h2.trans (by simp [v479324.up, v479324.v115716]),
    fun v i => (h3 v i).up, fun v i => (h4 v i).up, h5⟩
lemma v568754.congr (h : v568754 𝒜 c N w161820 V w528174) {w054641} (e : ∀ ω a, w054641 ω a = w528174 ω a) : v568754 𝒜 c N w161820 V w054641 := by
  rwa [funext₂ e]
lemma w630107 (w501155 : R → Option (ℕ × Bool)) (w980239 : R' → Option (ℕ × Bool)) (ω : R ⊕ R' → F) (j : ℕ × Bool) :
    w361913 w501155 (fun r => ω (.inl r)) j ≤ w361913 (Sum.elim w501155 w980239) ω j :=
  card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn
lemma w767388.v088443 {σ₁ : ℕ} {w501155 : R → Option (ℕ × Bool)} {w980239 : R' → Option (ℕ × Bool)} {ω : R ⊕ R' → F}
    (h : w767388 σ₁ (Sum.elim w501155 w980239) ω) : w767388 σ₁ w501155 fun r => ω (.inl r) :=
  fun j => (w630107 w501155 w980239 ω j).trans (h j)
lemma w767388.v665726 (σ₁ : ℕ) (w501155 : R → Option (ℕ × Bool)) : w767388 σ₁ w501155 0 := fun j => by simp [w361913]

private lemma w279663 {𝓕 : w441728} {i : ℕ} {C : Type} [Fintype C] (t : X → Prop) (q : Prop)
    (op : X → C → (Λ → 𝓕.W) → w654877) (h : ∀ v j, 𝓕.w588642 i _ (op v j)) (a : X → Λ → 𝓕.W) :
    w225675 𝓕.D ((∏ v, v777704 (t v) * ∏ j, op v j (a v)) * v777704 q) ≤ 2 ^ (card X * card C * 𝓕.w097175) := by
  have node : ∀ v, w225675 𝓕.D (v777704 (t v) * ∏ j, op v j (a v)) ≤ 2 ^ (card C * 𝓕.w097175) := fun v =>
    calc _ ≤ w225675 𝓕.D (v777704 (t v)) * w225675 𝓕.D (∏ j, op v j (a v)) := w162205
      _ ≤ 1 * ∏ j, w225675 𝓕.D (op v j (a v)) :=
        mul_le_mul (w345654 _) (w493967 ..) (w603083 ..) zero_le_one
      _ ≤ 1 * ∏ _j : C, (2 : ℝ) ^ 𝓕.w097175 :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => w603083 ..) fun j _ => 𝓕.w225675 (h v j) _) zero_le_one
      _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]
  calc _ ≤ w225675 𝓕.D (∏ v, v777704 (t v) * ∏ j, op v j (a v)) * w225675 𝓕.D (v777704 q) := w162205
    _ ≤ (∏ v, w225675 𝓕.D (v777704 (t v) * ∏ j, op v j (a v))) * 1 :=
      mul_le_mul (w493967 ..) (w345654 _) (w603083 ..) (prod_nonneg fun _ _ => w603083 ..)
    _ ≤ (∏ _v : X, (2 : ℝ) ^ (card C * 𝓕.w097175)) * 1 :=
      mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => w603083 ..) fun v _ => node v) zero_le_one
    _ = _ := by rw [mul_one, prod_const, card_univ, ← pow_mul, mul_comm, mul_assoc]

private lemma w016968 (𝓕 : w441728) :
    card (R → F) * card (X → Λ → 𝓕.W) ≤ 2 ^ (card R + card X * card Λ * 𝓕.lw) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ZMod.card, pow_add, ← pow_mul, mul_comm _ 𝓕.lw,
    pow_mul 2 𝓕.lw, mul_comm (card X)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left 𝓕.card _)

theorem v568754.v791119 {U B : Type} [Fintype U] [Fintype B] {w501155 : R → Option (ℕ × Bool)} (ok : 𝒜.v364617) (hk : 𝒜.k < 𝒜.km)
    (hR : v162585 𝒜.P 𝒜.k 𝒜.f w501155 V) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (I : (R → F) → (X → Λ → 𝒜.W) → U → Prop)
    (g : (R → F) → (X → Λ → 𝒜.W) → U → w599270 → w654877) (g' : (R → F) → (X → Λ → 𝒜.W) → U → (Bool ⊕ B → F) → w654877)
    (hg : ∀ κ a u, w279396 𝒜.P.w196953.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (I κ a u) (g κ a u))
    (hg' : ∀ κ a u s, g κ a u s = ∑ b : Bool ⊕ B → F, v777704 (∀ c, b (.inl c) = v777704 (s = some c)) * g' κ a u b)
    (hz : ∀ κ a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ a u b = 0)
    (h1 : card R ≤ 𝒜.nb) (h2 : card X * 𝒜.Γ.v115716 c ≤ 𝒜.nb) (h3 : card U ≤ 𝒜.nb)
    (h : v568754 𝒜 c N (w767388 𝒜.σ₁ w501155) V fun κ a => v777704 (q κ a) * ∏ u, v777704 (I κ a u)) :
    ∃ V', v162585 𝒜.P (𝒜.k + 1) (R := R ⊕ U × (Bool ⊕ B)) 𝒜.f
        (Sum.elim w501155 fun r => r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none) V' ∧
      v568754 (𝒜.next 1) c N (w767388 𝒜.σ₁ (Sum.elim w501155 fun r : U × (Bool ⊕ B) =>
        r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none)) V'
        fun ω a => v777704 (q (fun r => ω (.inl r)) a) * ∏ u, g' (fun r => ω (.inl r)) a u fun b => ω (.inr (u, b)) := by
  obtain ⟨C, _, st, op, hΛ, hC, w802905, w538570, w552858, hN, w847660, hV⟩ := h
  obtain ⟨hD, hF, hc, w604799⟩ := ok
  let M : (R → F) → (𝒜.w435135 → 𝒜.W) → (X → Λ → 𝒜.W) → w654877 := fun κ x a =>
    (∏ v, v777704 (∀ i, v795985 x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * v777704 (q κ a)
  have hep : ∀ κ x a, w988864 0 (𝒜.P.i₀ + 𝒜.k) (M κ x a) := fun κ x a =>
    (w988864.v227210 fun v _ => (w849728.v777704 _).f670928.mul (w988864.v227210 fun j _ => 𝒜.𝓕.f670928 (w552858 v j κ) _)).mul (w849728.v777704 _).f670928
  have w600442 : card X * card Λ ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hΛ).trans h2
  have hXC : card X * card C ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hC).trans h2
  have w254702 : ∀ x, ∑ κ, ∑ a, w225675 𝒜.P.w196953.D (M κ x a) ≤ 2 ^ (𝒜.nb * (1 + 𝒜.𝓕.lw + 𝒜.𝓕.w097175)) := fun x =>
    calc _ ≤ ∑ _κ : R → F, ∑ _a : X → Λ → 𝒜.W, (2 : ℝ) ^ (card X * card C * 𝒜.𝓕.w097175) :=
          sum_le_sum fun κ _ => sum_le_sum fun a _ => hD ▸ w279663 _ _ (op · · κ) (w552858 · · κ) a
      _ = (card (R → F) * card (X → Λ → 𝒜.W) : ℕ) * 2 ^ (card X * card C * 𝒜.𝓕.w097175) := by
          simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      _ ≤ 2 ^ (card R + card X * card Λ * 𝒜.𝓕.lw) * 2 ^ (card X * card C * 𝒜.𝓕.w097175) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast w016968 𝒜.𝓕) (by positivity)
      _ ≤ _ := by
          rw [← pow_add, mul_add, mul_add, mul_one]
          exact pow_le_pow_right₀ one_le_two
            (add_le_add (add_le_add h1 (Nat.mul_le_mul_right _ w600442)) (Nat.mul_le_mul_right _ hXC))
  have hF' : 𝒜.P.w196953.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.k + 1) 𝒜.P.h := hF.v121055 le_rfl (by omega) (by omega)
  refine ⟨_, hR.v791119 hF' M (fun κ _ => I κ) (fun κ _ => g κ) (fun κ _ => g' κ)
    (fun κ x => by simp only [hV, M, mul_assoc]) hep w254702 (fun κ _ => hg κ) (fun κ _ => hg' κ) (fun κ _ => hz κ) h3
    (le_of_eq_of_le (by ring) hc) w604799, C, inferInstance, fun v i ω => st v i fun r => ω (.inl r),
    fun v j ω => op v j fun r => ω (.inl r), hΛ, hC, fun v i => v129527.comp (w802905 v i) Sum.inl,
    fun v j => v129527.comp (w538570 v j) Sum.inl, fun v j ω => 𝒜.𝓕.mono (Nat.le_succ _) (w552858 ..),
    fun ω hω => hN _ hω.v088443, fun ω => w847660 _, fun ω x => ?_⟩
  simp only [M, mul_assoc]

lemma w388438 {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) : o097893 p = ∑ a, o097893 fun b => p (a, b) := by
  simp only [w088442, Fintype.sum_prod_type]
lemma w795530 {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) :
    o097893 p = o097893 (fun a => p (.inl a)) + o097893 fun b => p (.inr b) := by simp only [w088442, Fintype.sum_sum_type]
lemma w623061 {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : o097893 p ≤ o097893 q :=
  w280887 id fun a ha => ⟨a, h a ha, rfl⟩

lemma w031609 {Y S U : Type} [Fintype Y] [Fintype S] [Fintype U] {W : Type} [Fintype W] [Inhabited W] (d : W)
    (pl : Y → X × S) (hi : pl.Injective) (T : Y → (U → W) → w654877) (T' : X × S → (U → W) → w654877)
    (h1 : ∀ y, T' (pl y) = T y) (h2 : ∀ s, (¬ ∃ y, pl y = s) → ∀ w, T' s w = v777704 (∀ u, w u = d))
    (G : (Y → U → W) → w654877) : ∑ a : Y → U → W, (∏ y, T y (a y)) * G a = ∑ a : X → S × U → W,
      (∏ x, ∏ s, T' (x, s) fun u => a x (s, u)) * G fun y u => a (pl y).1 ((pl y).2, u) := by
  rw [w647255, ← w605539 (fun _ => d) _ hi]
  refine sum_congr rfl fun a _ => ?_
  rw [← Fintype.prod_prod_type fun s => T' s (a s), ← mul_assoc, ← w781523,
    Fintype.prod_of_injective pl hi _ (fun s => if ∃ y, pl y = s then T' s (a s) else 1)
      (fun s hs => ite_eq_right hs) fun y => by rw [ite_eq_left ⟨y, rfl⟩, h1], ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun s _ => by split_ifs with h <;> simp [h, h2 s, funext_iff]
lemma w304041 {Y S : Type} [Fintype Y] [Fintype S] (pl : Y → X × S) (hi : pl.Injective) (m : Y → ℕ)
    (m' : X → S → ℕ) (h1 : ∀ y, m' (pl y).1 (pl y).2 ≤ m y) (h2 : ∀ x s, (¬ ∃ y, pl y = (x, s)) → m' x s = 0) :
    ∑ x, ∑ s, m' x s ≤ ∑ y, m y := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_of_injective pl hi _ _ (fun s => h2 _ _) fun _ => rfl]
  exact sum_le_sum fun y _ => h1 y

lemma v568754.v485645 {S : Type} [Fintype S] (h : v568754 𝒜 c N w161820 V w528174) (pl : (R → F) → X → X' × S)
    (cand : X' × S → X) (hc : ∀ ω x, cand (pl ω x) = x) (ho : ∀ y, w300739 𝒜.Γ c' fun ω => pl ω (cand y) = y) :
    v568754 𝒜 (card S + c + 2 * c' + 414) N w161820 V fun ω (a : X' → S × Λ → 𝒜.W) =>
      w528174 ω fun x l => a (pl ω x).1 ((pl ω x).2, l) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, w911673, h7, w376869⟩ := h
  have hi : ∀ ω, (pl ω).Injective := fun ω => Function.LeftInverse.injective (hc ω)
  have k : ∀ m, m ≤ 𝒜.Γ.v115716 c → card S * m ≤ 𝒜.Γ.v115716 (card S + c + 2 * c' + 414) := fun m h =>
    (Nat.mul_le_mul_left _ h).trans ((w064912 _).trans (w881320 (by omega)))
  refine ⟨S × C, inferInstance, _, _, by simpa using k _ h1, by simpa using k _ h2,
    fun v i => ((h3 (cand (v, i.1)) i.2).v947633 (ho (v, i.1)) id none).mono (by omega),
    fun v j => ((h4 (cand (v, j.1)) j.2).v947633 (ho (v, j.1))
      (fun f (a : S × Λ → _) => f fun l => a (j.1, l)) 1).mono (by omega),
    fun v j κ => ?_, fun κ hκ => le_trans ?_ (w911673 κ hκ), fun κ o => ?_, fun κ x => ?_⟩
  ·
    split_ifs
    exacts [w614186.comp (𝓦 := 𝒜.w020218) (h5 ..) _, 𝒜.𝓕.w220534 1 (.inr rfl)]
  ·
    simp only [w388438, ← sum_add_distrib]
    refine w304041 _ (hi κ) _ _ (fun y => ?_) fun x s h => ?_
    · simp only [Prod.mk.eta, hc, ite_true]
      exact add_le_add le_rfl (w623061 fun j => mt fun e => by rw [e]; rfl)
    · simp [not_exists.1 h _]
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨((pl κ p.1).1, (pl κ p.1).2, p.2), by simpa [hc] using a, fun q hq => ?_⟩
    dsimp only at hq
    split_ifs at hq with e
    cases b (_, _) hq
    rw [e]
  ·
    have : Inhabited 𝒜.W := ⟨0⟩
    rw [w376869, w031609 0 _ (hi κ) (fun v w => v777704 (∀ i, v795985 x (st v i κ) (w i)) * ∏ j, op v j κ w) (fun s w => v777704 (∀ i,
      v795985 x (if pl κ (cand s) = s then st (cand s) i κ else none) (w i)) * ∏ j, if pl κ (cand s) = s then
      op (cand s) j κ w else 1) (by simp [hc]) fun s h w => by simp [not_exists.1 h _, v795985]]
    simp only [prod_mul_distrib, w781523, Fintype.prod_prod_type, Prod.forall, id, ite_apply, Pi.one_apply]

variable {Q w309906 w657451 P : Type} [Fintype Q] [Fintype w309906] [Fintype w657451] [Fintype P] {en : P → Bool → w657451} {c₁ c₂ : ℕ}
def w236419 {𝓦 : w614186} {Λ U C : Type} [Fintype U] [Fintype C] (N : ℕ) (g : (w657451 → Λ → 𝓦.W) → w654877)
    (g' : (w657451 → Λ ⊕ U → 𝓦.W) → Prop) (lv : w657451 → U → Prop) (op : w657451 → C → (Λ ⊕ U → 𝓦.W) → w654877) : Prop :=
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
  let pl : (Q × w309906) × w657451 → X × Q × w657451 := fun s => (w326395 s.1.1 s.2 s.1.2, s.1.1, s.2)
  have hi : pl.Injective := by
    rintro ⟨⟨q, o⟩, v⟩ ⟨⟨q', o'⟩, v'⟩ h
    obtain ⟨h, rfl, rfl⟩ : w326395 q v o = w326395 q' v' o' ∧ q = q' ∧ v = v' := by simpa [pl] using h
    rw [w573381 _ _ h]
  have k : ∀ (A B : Type) [Fintype A] [Fintype B], card A ≤ 𝒜.Γ.v115716 c → w943200 𝒜.z c₂ B →
      card (A ⊕ (Q × w657451) × B) ≤ 𝒜.Γ.v115716 (c + card (Q × w657451) + c₁ + c₂ + 2) := fun A B _ _ a b => by
    rw [Fintype.card_sum]
    exact (w215399 a (le_trans ((w943200.w220534 _).v227210 b) w016631)).trans (w881320 (by omega))
  obtain ⟨L, L1, L2⟩ : ∃ L : X × Q × w657451 → (R → F) → (U → Prop) × (C' → (Λ ⊕ U → 𝒜.W) → w654877),
      (∀ s, L (pl s) = fun ω => (lv s.1.1 s.1.2 ω s.2, op' s.1.1 s.1.2 ω s.2)) ∧
      ∀ y, (¬ ∃ s, pl s = y) → L y = fun _ => (fun _ => False, fun _ => 1) :=
    ⟨Function.extend pl _ _, hi.extend_apply _ _, fun y => Function.extend_apply' _ _ _⟩
  have w556393 : ∀ y, (∀ u, w300739 𝒜.Γ c₁ fun ω => (L y ω).1 u) ∧ (∀ u, w300739 𝒜.Γ c₁ fun ω => (L y ω).2 u) ∧
      ∀ ω u, 𝒜.w588642 _ ((L y ω).2 u) := fun y => by
    by_cases e : ∃ s, pl s = y
    · obtain ⟨s, rfl⟩ := e; rw [L1]; exact ⟨w802905 _ _ _, w538570 _ _ _, fun ω => (hg ..).1 _⟩
    · rw [L2 y e]; exact ⟨fun _ => w300739.const _, fun _ => w300739.const _, fun _ _ => 𝒜.𝓕.w220534 1 (.inr rfl)⟩
  refine ⟨C ⊕ (Q × w657451) × C', inferInstance, fun v => Sum.elim (st v) fun i ω =>
    if (L (v, i.1) ω).1 i.2 then some none else none, fun v => Sum.elim (fun j ω a => op v j ω fun l => a (.inl l))
    fun j ω a => (L (v, j.1) ω).2 j.2 fun l => a (l.map id (j.1, ·)), k _ _ h1 hU, k _ _ h2 hC, ?_, ?_, ?_,
    fun κ hκ => ?_, fun κ o => ?_, fun ω x => ?_⟩
  ·
    rintro v (i | i)
    exacts [(h3 ..).mono (by omega), (((w556393 _).1 _).map fun p => if p then some none else none).w138154.mono (by omega)]
  ·
    rintro v (i | i)
    exacts [w634662.mono (v129527.map (h4 ..) fun f (a : _ ⊕ _ → _) => f fun l => a (.inl l)) (by omega),
      (((w556393 _).2.1 _).map fun f (a : _ ⊕ _ → _) => f fun l => a (l.map id (i.1, ·))).w138154.mono (by omega)]
  ·
    rintro v (i | i) κ
    exacts [w614186.comp (𝓦 := 𝒜.w020218) (h5 ..) _, w614186.comp (𝓦 := 𝒜.w020218) ((w556393 _).2.2 _ _) _]
  ·
    simp only [w795530, w388438 (α := Q × w657451), Sum.elim_inl, Sum.elim_inr]
    rw [sum_congr rfl fun v _ => by rw [add_add_add_comm, ← sum_add_distrib], sum_add_distrib]
    refine add_le_add (le_trans (sum_le_sum fun v _ => add_le_add le_rfl
      (w623061 fun j => mt fun e => by rw [e]; rfl)) (w911673 κ hκ)) (le_trans (w304041 pl hi (fun s =>
      o097893 (lv s.1.1 s.1.2 κ s.2) + o097893 (op' s.1.1 s.1.2 κ s.2 · ≠ 1)) _ (fun y => ?_) fun x s h => ?_)
      (le_trans ?_ (hm κ hκ)))
    · simp only [Prod.mk.eta, L1]
      exact add_le_add (w623061 (by simp)) (w623061 fun j => mt fun e => by rw [e]; rfl)
    · simp [L2 _ h, funext_iff]
    · simp only [Fintype.sum_prod_type]
      exact sum_le_sum fun q _ => sum_le_sum fun o _ => (hg ..).2.1
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨(p.1, .inl p.2), a, ?_⟩
    rintro ⟨v, i | i⟩ hq
    · cases b (_, _) hq; rfl
    · simp at hq
  have e1 : ∀ G : (X → Λ ⊕ (Q × w657451) × U → 𝒜.W) → w654877,
      ∑ a, G a = ∑ a : X → Λ → 𝒜.W, ∑ y : X → _ → 𝒜.W, G fun x => Sum.elim (a x) (y x) := fun G => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
      fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
      fun a => by congr 1; ext x (l | l) <;> rfl
  rw [w376869, e1]
  refine sum_congr rfl fun a _ => ?_
  simp only [(hg _ _ _).2.2]
  rw [← Fintype.prod_prod_type' (fun (q : Q) (o : w309906) => _), ← w763400, ← w058609]
  have : Inhabited 𝒜.W := ⟨0⟩
  have := w031609 0 pl hi _ (fun s w => v777704 (∀ u, ¬ (L s ω).1 u → w u = 0) * ∏ j, (L s ω).2 j (Sum.elim (a s.1) w))
    (fun _ => rfl) (fun s h w => by simp [L2 s h])
    fun y => ∏ s : Q × w309906, v777704 (g' s.1 s.2 ω fun v => Sum.elim (a (w326395 s.1 v s.2)) (y (s, v)))
  simp only [L1, Fintype.prod_prod_type (α₁ := Q × w309906), ← prod_mul_distrib] at this
  rw [this, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e2 : ∀ v s, (fun l => Sum.elim (a v) (y v) (Sum.map id (s, ·) l)) = Sum.elim (a v) fun u => y v (s, u) :=
    fun v s => by ext (l | l) <;> rfl
  have w694113 : ∀ (p : Prop) w, v795985 x (if p then some none else none) w ↔ (¬ p → w = 0) := fun p w => by
    by_cases p <;> simp [*, v795985]
  simp only [Sum.forall, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, e2, w694113, ← w123454, prod_mul_distrib,
    Fintype.prod_prod_type (α₁ := Q × w657451), Prod.forall (α := Q × w657451), ← w781523 (X := Q × w657451),
    Fintype.prod_prod_type (α₁ := Q) (α₂ := w309906), ← w781523 (X := Q), ← w781523 (X := w309906), pl]
  rw [prod_congr rfl fun q _ => prod_congr rfl fun o _ => congrArg (fun w => v777704 (g' q o ω w))
    (funext fun v => e2 (w326395 q v o) (q, v))]
  ring

lemma v568754.w120991 {U C' : Type} [Fintype U] [Fintype C'] (hU : w943200 𝒜.z c₂ U) (hC : w943200 𝒜.z c₂ C')
    (w326395 : Q → w657451 → w309906 → X) (w573381 : ∀ q v, (w326395 q v).Injective) (cl : P × Fin 𝒜.z → U)
    {g : Q → w309906 → (R → F) → (w657451 → Λ → 𝒜.W) → w654877} {ld : Q → w309906 → (R → F) → P → ℕ} {m : Q → w309906 → (R → F) → ℕ}
    {lv : Q → w309906 → (R → F) → w657451 → U → Prop} {op' : Q → w309906 → (R → F) → w657451 → C' → (Λ ⊕ U → 𝒜.W) → w654877}
    (w802905 : ∀ q o v u, w300739 𝒜.Γ c₁ (lv q o · v u)) (w538570 : ∀ q o v u, w300739 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, w197049 (𝓦 := 𝒜.w020218) (m q o ω) en (ld q o ω) (g q o ω) cl (lv q o ω) (op' q o ω))
    (hm : ∀ ω, w161820 ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : v568754 𝒜 c N w161820 V fun ω a => w528174 ω a * ∏ q, ∏ o, g q o ω fun v => a (w326395 q v o)) :
    v568754 𝒜 (c + card (Q × w657451) + c₁ + c₂ + 2) (N + N') w161820 V
      fun ω (a : X → Λ ⊕ (Q × w657451) × U → 𝒜.W) => w528174 ω (fun x l => a x (.inl l)) *
        v777704 (∀ q o, w265480 en (ld q o ω) fun v s => a (w326395 q v o) (.inr ((q, v), cl s))) :=
  v568754.w172888 (g' := fun q o ω w => w265480 en (ld q o ω) fun v s => w v (.inr (cl s))) hU hC w326395 w573381 w802905 w538570 hg hm h

lemma v568754.rw {T : Type} (w326395 : Q → w657451 → w309906 → X) (w573381 : ∀ q v, (w326395 q v).Injective)
    {ν : Q → w309906 → (R → F) → T} (hν : ∀ q o, w300739 𝒜.Γ c₁ (ν q o))
    (g : Q → T → (w657451 → Λ → 𝒜.W) → w654877) (ld : Q → T → P → ℕ) (m : Q → T → ℕ)
    (hg : ∀ q o ω, (∀ p, ld q (ν q o ω) p ≤ 𝒜.z) ∧ m q (ν q o ω) ≤ 𝒜.z ∧
      w765278 (𝓦 := 𝒜.w020218) (m q (ν q o ω)) en (ld q (ν q o ω)) (g q (ν q o ω)))
    (hm : ∀ ω, w161820 ω → ∑ q, ∑ o, m q (ν q o ω) ≤ N')
    (h : v568754 𝒜 c N w161820 V fun ω a => w528174 ω a * ∏ q, ∏ o, g q (ν q o ω) fun v => a (w326395 q v o)) :
    v568754 𝒜 (c + card (Q × w657451) + c₁ + card P + 5) (N + card w657451 * N') w161820 V
      fun ω (a : X → Λ ⊕ (Q × w657451) × (P × Fin 𝒜.z ⊕ Fin 𝒜.z) → 𝒜.W) => w528174 ω (fun x l => a x (.inl l)) *
        v777704 (∀ q o, w265480 en (ld q (ν q o ω)) fun v s => a (w326395 q v o) (.inr ((q, v), .inl s))) := by
  choose lv op H using fun q n => show ∃ lv, ∃ op : w657451 → Fin 𝒜.z → _, (∃ o ω, ν q o ω = n) →
      w197049 (𝓦 := 𝒜.w020218) (U := P × Fin 𝒜.z ⊕ Fin 𝒜.z) (card w657451 * m q n) en (ld q n) (g q n) Sum.inl lv op by
    by_cases hn : ∃ o ω, ν q o ω = n
    · obtain ⟨o, ω, rfl⟩ := hn
      obtain ⟨lv, op, h⟩ := (hg q o ω).2.2.v651521 (hg q o ω).1 (hg q o ω).2.1
      exact ⟨lv, op, fun _ => h⟩
    · exact ⟨default, default, fun h => absurd h hn⟩
  exact v568754.w120991 (((w943200.w220534 P).v227210 w943200.fin).v078602 w943200.fin) (w943200.fin.mono (by omega)) w326395 w573381 _
    (fun q o v u => (hν q o).map (lv q · v u)) (fun q o v u => (hν q o).map (op q · v u))
    (fun q o ω => H _ _ ⟨o, ω, rfl⟩)
    (fun ω hω => by simp only [← mul_sum]; exact Nat.mul_le_mul_left _ (hm ω hω)) h
end
end w357961.v810778.v900361
