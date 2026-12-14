module

public import P.M81659
public import P.M47381

@[expose] public section

namespace w357961.v810778.w047098
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable [V : Val] {H G w865836 w536022 N X : Type} [Fintype H] [Fintype G] [Fintype w865836] [Fintype w536022]
  [Fintype N]
  {κ σ R l β ld J z lo hi acc D j : ℕ} {T : w862380 H G w536022 ((Bool × Fin β) × N) (Fin ld × N)}

lemma use (hV : V.v364617 D j (j + 1)) (hd : w516496 1 T.w842519) (w573381 : ∀ v, w516496 1 (T.w934137 v))
    (hF : w323743 H G w865836 w536022 ((Bool × Fin β) × N) (Fin ld × N) κ σ R) (ε : w865836 × N ≃ v188849 l) (v₀ : H)
    (i₀ : G)
    (e : w412838 κ H w865836 w536022 ((Bool × Fin β) × N) (v188849 l)) {fl : G → Equiv.Perm H} (hc : w591428 fl)
    (hβ : 0 < β)
    {B : w036615 X J z} {I : X → Prop} (hB : B.Spec lo hi acc I)
    {toX : (H × (Bool × Fin β) × N → F) → X}
    (hT : ∀ s (x : w865836 → _), T.w917848 fl κ s x = B.v333374 lo hi j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i)) {p : w049791}
    (h1 : p.e + 2 * card w865836 ≤ acc * κ) (h2 : lo * card w865836 ≤ p.b) (h3 : p.ζ + lo * card w865836 ≤ hi * κ)
    (h4 : 804 * v791575 (card w865836) R σ ≤ p.m) :
    ∃ A : v900361.w767177 (w689164 l) H G β ld, v900361.w754777 D j p fl π A ∧
      ∀ s v, w101355 ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l +
        400404 * v791575 (card w865836) R σ) (A s v) := by
  obtain ⟨A, hA, hP⟩ := w606078 ε v₀ i₀ e hd w573381 hF hc hβ
  refine ⟨A, ?_, hP⟩
  intro x
  have hN : ∀ s, w225675 D (B.v333374 lo hi j κ I (fun b => toX (w983708 ε x b)) s) ≤ 2 ^ p.m := fun s => by
    rw [← hT]
    exact ((w616378 hd w573381 hF fl s (ι := Unit ⊕ w865836 × (H × (Bool × Fin β) × N))
      (X := fun a b k => a (.inr (b, k))) fun _ _ => w843220.v910903 _).w847700 hV
      (Sum.elim (fun _ => 0) fun q => w983708 ε x q.1 q.2)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  convert w344239 hB h1 h2 h3 _ hN using 1
  · simp only [hI, w983708]
    exact ⟨fun h b v t i => by rw [h], fun h v t => funext fun w => by
      obtain ⟨⟨b, i⟩, rfl⟩ := ε.surjective w; exact h b v t i⟩
  · funext s
    exact (hA x s).trans (hT s _)
end

lemma w267678 {k d : ℕ} {g : Fin d → v188849 k} (h : Submodule.span w367924 (Set.range g) = ⊤) :
    w591428 fun i => Equiv.addRight (g i) := by
  intro Q hQ v v' w573381
  have key : ∀ a ∈ Submodule.span w367924 (Set.range g), ∀ w, Q (w + a) ↔ Q w := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact (hQ · i)
    | zero => simp
    | add x y _ _ hx hy => intro w; rw [← add_assoc, hy, hx]
    | smul c x _ hx =>
      intro w
      rcases (show c = 0 ∨ c = 1 by revert c; decide) with rfl | rfl <;> simp [hx]
  simpa using (key (v' - v) (by simp [h]) v).2 w573381

@[reducible] def v565515 (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Unit, fun _ => j, fun _ => φ⟩
lemma w149651 (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : (v565515 j φ).v753664 j φ :=
  ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩

def w740262 (h d β ld : ℕ) : ℕ := 7 + 2 * β * h + 2 * β + h * d * ld + h
def w067778 (h d β ld : ℕ) : ℕ := h * (h + 1) + 12 + 2 * β * h + 2 * β + 2 * d * ld + 24 * β * h +
  (2 * d * (2 * β * h + 1) + 2 * β + 1) + 400404 * (4 * (w740262 h d β ld + 2))

lemma w512666 {m n l c : ℕ} (hn : 0 < n) (h : m * n = 2 ^ l) :
    v791575 m (c * n) (l + 1) ≤ 4 * (c + 2) * (2 ^ l * w553964 (2 ^ l)) := by
  rw [v791575, w553964, Nat.log_pow (by norm_num), ← h]
  calc _ ≤ m * ((c + 2) * n * (l + 1)) * (4 * (l + 1) ^ 2) := by
        gcongr <;> nlinarith [Nat.mul_le_mul (le_refl (c * n)) (Nat.le_add_left 1 l),
          Nat.mul_le_mul (show 1 ≤ n by omega) (le_refl (l + 1))]
    _ = _ := by ring

lemma w028071 {m c K : ℕ} (hc : 0 < c) (h1 : 3 * c ≤ K) (h2 : K ≤ m) : 2 * m ≤ K * (m / c) := by
  have hq : 3 ≤ m / c := (Nat.le_div_iff_mul_le hc).2 (by nlinarith)
  have hm := Nat.lt_mul_div_succ m hc
  nlinarith [Nat.mul_le_mul_right (m / c) h1, Nat.mul_le_mul_left c hq]

lemma w608361 {m n κ K C : ℕ} (hK : 0 < K) (hC : 1 ≤ C) (h1 : 2 * m ≤ K * κ) (h2 : 2 * K ≤ n) :
    C * (m * n) / K + 2 * m ≤ C * n * κ := by
  refine Nat.le_of_mul_le_mul_right (c := K) ?_ hK
  have hq := Nat.div_mul_le_self (C * (m * n)) K
  nlinarith [Nat.mul_le_mul_left (C * n) h1, Nat.mul_le_mul_right K h1,
    Nat.mul_le_mul_right (κ * K) h2, Nat.mul_le_mul_right (n * κ * K) hC]
lemma v463046 {m n κ K C' E : ℕ} (hK : 0 < K) (hC : K * E ≤ C') (h1 : 2 * m ≤ K * κ) :
    C' * (m * n) / K + E * n * m ≤ C' * n * κ := by
  refine Nat.le_of_mul_le_mul_right (c := K) ?_ hK
  have hq := Nat.div_mul_le_self (C' * (m * n)) K
  nlinarith [Nat.mul_le_mul_left (C' * n) h1, Nat.mul_le_mul_right (n * m) hC]

lemma w244812 {m n c : ℕ} (hn : 20 ≤ n) :
    m * (5 + n / 4) + 2 * (m / (4 * c)) * (c * n) ≤ m * n := by
  have hq := Nat.div_mul_le_self m (4 * c)
  have h5 : 2 * (5 + n / 4) ≤ n := by omega
  nlinarith [Nat.mul_le_mul_left m h5, Nat.mul_le_mul_right n hq]

lemma w990658 (b : ℕ) : ∃ n₀, ∀ S n, 1 ≤ S → n₀ * S ^ 3 ≤ n →
    (S + b) * n + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4) := by
  obtain ⟨b₀, hb₀⟩ := @w465553 Val.v509967 5 3
  refine ⟨4 * b₀ + 4 * b + 4, fun S n hS hn => ?_⟩
  have h1 : (4 * b₀ + 4 * b + 4) * S ≤ n :=
    le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) S)) hn
  have a1 := Nat.mul_le_mul_left (4 * b₀ + 4) hS
  have a2 := Nat.mul_le_mul_left (4 * b) hS
  have h2 : 4 * b₀ + 4 ≤ n := by nlinarith
  have h3 : n ≤ 5 * (n / 4) + 2 := by omega
  have h5 : S + 4 * b ≤ n := by nlinarith
  calc _ = (S + 4 * b) * n + 4 := by ring
    _ ≤ n * n + n * n := by nlinarith [Nat.mul_le_mul_right n h5]
    _ ≤ (5 * (n / 4) + 2) ^ 3 := by
      nlinarith [Nat.mul_le_mul h3 h3,
        Nat.mul_le_mul_right ((5 * (n / 4) + 2) * (5 * (n / 4) + 2))
          (by omega : 2 ≤ 5 * (n / 4) + 2)]
    _ ≤ 2 ^ (n / 4) := hb₀ _ (by omega)

lemma w250658 {Q H G w536022 L Y X : Type} [Fintype Q] [Fintype H] [Fintype G] [Fintype w536022] [Fintype L]
    [Fintype Y] [Nonempty Q] {J z lo hi acc D a : ℕ} (v₀ : H) {fl : G → Equiv.Perm H}
    {B : Q → w036615 X J z} {I : Q → X → Prop} (hB : ∀ q, (B q).Spec lo hi acc (I q))
    {toX : (H × L → F) → X} (hW : ∀ q j, w962155 Y fl toX ((B q).t j))
    (nm : w053045 J z ↪ (w536022 → F)) (h1 : lo ≤ D) (h2 : hi + z ≤ D)
    (ha : card Q * (card H + 1) + (2 * (5 + card w536022) + (card H + 1) * card L +
      2 * card G * card Y) ≤ a) :
    ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.v753664 j φ → ∀ q,
      ∃ T : w862380 H G w536022 L Y, w516496 1 T.w842519 ∧ (∀ v, w516496 1 (T.w934137 v)) ∧
        ∀ (w865836 : Type) [Fintype w865836] (κ : ℕ) s (x : w865836 → _),
        T.w917848 fl κ s x = (B q).v333374 lo hi j κ (I q) (fun b => toX (x b)) s := by
  choose A hA using hW
  obtain ⟨φ, hφ, hT⟩ := w799681 (T := Q × Option H)
    (A := ((w559729 ⊕ w536022) ⊕ H × L) ⊕ ((w559729 ⊕ w536022) ⊕ L ⊕ (Bool × G) × Y))
    (fun t w => t.2.elim (w017924 lo hi (B t.1) (I t.1) toX nm fun k => w (.inl k))
      fun v => w749802 (B t.1) nm v₀ (A t.1) v fun k => w (.inr k)) (by
      simp
      nlinarith [ha])
  refine ⟨φ, fun v => ?_, fun V j hV q =>
    ⟨w743424 lo hi (B q) (I q) toX nm v₀ (A q) j, ?_, fun v => ?_,
    fun w865836 _ κ s x => w982434 lo hi (B q) (I q) toX nm v₀ (A q) fl (hA q) j s x⟩⟩
  · obtain ⟨⟨q, o⟩, u, hu⟩ := hφ v
    rw [hu]
    rcases o with _ | w
    · exact w688910 lo hi (B q) (I q) toX nm h1 h2 fun k => u (Sum.inl k)
    refine w031697 (B q) nm v₀ (A q) (fun j => ?_) w fun k => u (Sum.inr k)
    have := (hB q).1 j
    exact abs_le.2 ⟨by omega, by omega⟩
  · exact w987486 ((hT V j hV (q, none)).comp (g := fun u => Sum.elim u 0)
      fun k => by rcases k with k | k; exacts [w843220.v910903 _, w843220.const _]) fun u => rfl
  · exact w987486 ((hT V j hV (q, some v)).comp (g := fun u => Sum.elim 0 u)
      fun k => by rcases k with k | k; exacts [w843220.const _, w843220.v910903 _]) fun u => rfl

lemma w949554 [V : Val] {H G X : Type} [Fintype H] [Fintype G] {l β ld J b K C C' n D j : ℕ}
    (hV : V.v364617 D j (j + 1)) {T : w862380 H G (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)}
    (hd : w516496 1 T.w842519) (w573381 : ∀ v, w516496 1 (T.w934137 v)) (v₀ : H) (i₀ : G)
    {fl : G → Equiv.Perm H} (hc : w591428 fl) (hβ : 0 < β)
    {B : w036615 X J (b * n)} {I : X → Prop} (hB : B.Spec ((C + b) * n) (C' * n) (C * n) I)
    {toX : (H × (Bool × Fin β) × Fin n → F) → X}
    (hT : ∀ (w865836 : Type) [Fintype w865836] (κ : ℕ) s (x : w865836 → _),
      T.w917848 fl κ s x = B.v333374 ((C + b) * n) (C' * n) j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i))
    (hK : w067778 (card H) (card G) β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n)
    (hm : n ∣ 2 ^ l)
    (hl : K * n ≤ 2 ^ l) : ∃ A : v810778.v900361.w767177 (w689164 l) H G β ld,
      v810778.v900361.w754777 D j
        ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * w553964 (2 ^ l)⟩ fl π A ∧
        ∀ s v, w101355 (K * 2 ^ l * w553964 (2 ^ l)) (A s v) := by
  obtain ⟨m, hm'⟩ := hm
  have hmn : m * n = 2 ^ l := by rw [hm', mul_comm]
  unfold w067778 at hK
  have hK0 : 0 < K := by omega
  have w143865 : 0 < n := by omega
  have w691230 : K ≤ m := Nat.le_of_mul_le_mul_right (hmn ▸ hl) w143865
  have hH : 0 < card H := Fintype.card_pos_iff.2 ⟨v₀⟩
  have w148024 : 0 < 4 * (card H * (2 * β)) := by positivity
  have hκ := w028071 w148024 (K := K)
    (by rw [show 3 * (4 * (card H * (2 * β))) = 24 * β * card H by ring]; omega) w691230
  have hu := w512666 (c := w740262 (card H) (card G) β ld) w143865 hmn
  have w126279 : 2 ^ l ≤ 2 ^ l * w553964 (2 ^ l) := Nat.le_mul_of_pos_right _ (by unfold w553964; positivity)
  let ε : Fin m × Fin n ≃ v188849 l := Fintype.equivOfCardEq (by simpa using hmn)
  obtain ⟨e⟩ : Nonempty (w412838 (m / (4 * (card H * (2 * β)))) H (Fin m) (Fin (n / 4))
      ((Bool × Fin β) × Fin n) (v188849 l)) := Function.Embedding.nonempty_of_card_le (by
    simpa [hmn, mul_assoc] using w244812 (m := m) (n := n) (c := card H * (2 * β)) (by omega))
  have hF : w323743 H G (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)
      (m / (4 * (card H * (2 * β)))) (l + 1) (w740262 (card H) (card G) β ld * n) := by
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · rw [Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_div_le m _)
    · rw [Fintype.card_fin, pow_succ', ← hmn]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ w143865)
    · have := Nat.le_mul_of_pos_right (card H) w143865
      have := Nat.div_le_self n 4
      simp [w740262]
      nlinarith
  have hs := Nat.mul_le_mul_right (2 ^ l * w553964 (2 ^ l))
    ((Nat.add_le_add_right (Nat.le_add_left _ _) _).trans hK)
  have hs' := Nat.mul_le_mul_left (2 * card G * (2 * β * card H + 1) + 2 * β + 1) w126279
  rw [add_mul, mul_assoc 400404, ← mul_assoc K] at hs
  obtain ⟨A, hA, hP⟩ := use hV hd w573381 hF ε v₀ i₀ e hc hβ hB (hT _ _) hI
    (p := ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * w553964 (2 ^ l)⟩)
    (by simpa [← hmn] using w608361 hK0 hC hκ hn)
    (le_of_eq (by simp only [← hmn, Fintype.card_fin]; ring))
    (by simpa [← hmn] using v463046 (n := n) hK0 hC' hκ) (by simp only [Fintype.card_fin]; omega)
  exact ⟨A, hA, fun s v => w550935 (hP s v) (by rw [Fintype.card_fin]; omega)⟩

theorem w339272 {k d β ld b K C C' n J : ℕ} {g : Fin d → v188849 k} (hd : 0 < d) (hβ : 0 < β)
    (hg : Submodule.span w367924 (Set.range g) = ⊤) {dec : ∀ (π : Equiv.Perm (v188849 k)), DecidablePred
      fun x : v188849 k → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) => ∀ v, (x v).2 = (x (π v)).1}
    {w399631 : DecidableEq (v188849 k)} {w514551 : Fintype (v188849 k × Fin d)} {w532452 : DecidableEq (v188849 k × Fin d)}
    (h : ∀ π : Equiv.Perm (v188849 k),
      v092584 (fun x => @ite _ (∀ v, (x v).2 = (x (π v)).1) (dec π x) 1 0)
      (@w262327 _ (v188849 k × Fin d) Pi.instFintype w399631 w514551 w532452 _ (fun p c => cond c (p.1 + g p.2) p.1)
        fun _ => ld * n)
      J ((C + b) * n) (C' * n) (C * n) (b * n))
    (hK : w067778 (2 ^ k) d β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n)
    (w513829 : J + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4)) :
    ∃ φ : (Fin (K * n) → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧
      ∀ (V : Val) (D j l : ℕ), V.v753664 j φ → (C + C' + b) * n ≤ D → n ∣ 2 ^ l → K * n ≤ 2 ^ l →
        ∀ q : v188849 k,
        ∃ A : v810778.v900361.w767177 (w689164 l) (v188849 k) (Fin d) β ld,
          v810778.v900361.w754777 D j
            ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * w553964 (2 ^ l)⟩
            (fun i => Equiv.addRight (g i)) (· + q) A ∧ ∀ s v, w101355 (K * 2 ^ l * w553964 (2 ^ l)) (A s v) ∧
          ∀ a, w988864 j (j + 1) (A s v a) ∧ w225675 D (A s v a) ≤ 2 ^ (2 * (K * 2 ^ l * w553964 (2 ^ l))) := by
  rw [show (Pi.instFintype : Fintype (v188849 k)) = w717117 from Subsingleton.elim _ _] at h
  choose B hBg hB using fun q : v188849 k =>
    w279090 (h (.addRight q)) (le_of_eq (add_mul ..))
  obtain ⟨e⟩ : Nonempty ((Fin β × Fin n → F) ≃ Fin (2 ^ (β * n))) :=
    ⟨Fintype.equivFinOfCardEq (by simp)⟩
  obtain ⟨w993397, hV2⟩ : ∃ w993397 : ((Bool × Fin β) × Fin n → F) → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)),
      ∀ y y', (w993397 y).2 = (w993397 y').1 ↔ ∀ t i, y ((true, t), i) = y' ((false, t), i) :=
    ⟨fun y => (e fun p => y ((false, p.1), p.2), e fun p => y ((true, p.1), p.2)), fun y y' => by
      simp only [e.apply_eq_iff_eq, funext_iff, Prod.forall]⟩
  obtain ⟨nm⟩ : Nonempty (w053045 J (b * n) ↪ (Fin (n / 4) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [add_assoc] using w513829)
  have hn1 : 1 ≤ n := by unfold w067778 at hK; omega
  have w379275 := (Nat.mul_le_mul_right n (show 2 ^ k * (2 ^ k + 1) + 12 + 2 * β * 2 ^ k + 2 * β +
    2 * d * ld ≤ w067778 (2 ^ k) d β ld by unfold w067778; omega)).trans (Nat.mul_le_mul_right n hK)
  obtain ⟨φ, hφ, w375616⟩ := w250658 (D := (C + C' + b) * n) (a := K * n) 0 hB
    (fun q j => w821625 (Y := Fin ld × Fin n) (fl := fun i => Equiv.addRight (g i)) (hBg q j)
      (by simp) w993397) nm (by nlinarith) (by nlinarith) (by
      simp
      nlinarith [Nat.div_le_self n 4, Nat.mul_le_mul_left (2 ^ k * (2 ^ k + 1)) hn1])
  refine ⟨φ, hφ, fun V D j l hV hD hm hl q => ?_⟩
  have hS : (v565515 j φ).v364617 D j (j + 1) :=
    fun _ => ⟨le_rfl, j.lt_succ_self, fun v => (hφ v).trans (by exact_mod_cast hD)⟩
  obtain ⟨T, hd', hv', w325299⟩ := w375616 _ j (w149651 j φ) q
  obtain ⟨A, hA, hP⟩ := w949554 (V := v565515 j φ) hS hd' hv' 0 ⟨0, hd⟩ (w267678 hg) hβ (hB q)
    (toX := fun y v => w993397 fun l => y (v, l)) w325299 (π := (· + q))
    (fun y => forall_congr' fun v => hV2 _ _) (by simpa using hK) hC hC' hn hm hl
  exact ⟨A, hA, fun s v => ⟨w516496.lift' (V := v565515 j φ) (fun _ => hV) (hP s v), fun a =>
    ⟨w516496.f670928 (V := v565515 j φ) (hP s v) hS fun p => a p.1 p.2,
      w516496.w847700 (V := v565515 j φ) (hP s v) hS fun p => a p.1 p.2⟩⟩⟩

end
end w357961.v810778.w047098
