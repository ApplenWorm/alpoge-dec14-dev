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
variable [V : Val] {H G w865836 w536022 N X : Type} [Fintype H] [Fintype G] [Fintype w865836] [Fintype w536022] [Fintype N]
  {κ σ R l β ld J z lo hi acc D j : ℕ} {T : w862380 H G w536022 ((Bool × Fin β) × N) (Fin ld × N)}

lemma use (hV : V.v364617 D j (j + 1)) (hd : w516496 1 T.w842519) (w573381 : ∀ v, w516496 1 (T.w934137 v))
    (hF : w323743 H G w865836 w536022 ((Bool × Fin β) × N) (Fin ld × N) κ σ R) (ε : w865836 × N ≃ v188849 l) (v₀ : H) (i₀ : G)
    (e : w412838 κ H w865836 w536022 ((Bool × Fin β) × N) (v188849 l)) {fl : G → Equiv.Perm H} (hc : w591428 fl) (hβ : 0 < β)
    {B : w036615 X J z} {I : X → Prop} (hB : B.Spec lo hi acc I) {toX : (H × (Bool × Fin β) × N → F) → X}
    (hT : ∀ s (x : w865836 → _), T.w917848 fl κ s x = B.v333374 lo hi j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i)) {p : w049791}
    (h1 : p.e + 2 * card w865836 ≤ acc * κ) (h2 : lo * card w865836 ≤ p.b) (h3 : p.ζ + lo * card w865836 ≤ hi * κ)
    (h4 : 804 * v791575 (card w865836) R σ ≤ p.m) : ∃ A : v900361.w767177 (w689164 l) H G β ld, v900361.w754777 D j p fl π A ∧
      ∀ s v, w101355 ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * v791575 (card w865836) R σ) (A s v) := by
  obtain ⟨A, hA, hS⟩ := w606078 ε v₀ i₀ e hd w573381 hF hc hβ
  refine ⟨A, fun x => ?_, hS⟩
  have : Nonempty (H × (Bool × Fin β) × v188849 l) := ⟨(v₀, (false, ⟨0, hβ⟩), 0)⟩
  have hn : ∀ s, w225675 D (B.v333374 lo hi j κ I (fun b => toX (w983708 ε x b)) s) ≤ 2 ^ p.m := fun s => by
    have := (w616378 hd w573381 hF fl s (X := fun (a : H × (Bool × Fin β) × v188849 l → F) => w983708 ε fun u t k => a (u, t, k))
      fun _ _ => w843220.v910903 _).w847700 hV fun q => x q.1 q.2.1 q.2.2
    rw [← hT]
    exact this.trans (pow_le_pow_right₀ one_le_two (by omega))
  have key : (∀ v t, x v (true, t) = x (π v) (false, t)) ↔ ∀ b, I (toX (w983708 ε x b)) := by
    simp only [hI, w983708, funext_iff, ε.surjective.forall, Prod.forall]
    exact ⟨fun h b v t i => h v t b i, fun h v t b i => h b v t i⟩
  rw [propext key]
  convert w344239 hB h1 h2 h3 (fun b => toX (w983708 ε x b)) hn using 2 with s
  exact (hA x s).trans (hT s _)
end

lemma w267678 {k d : ℕ} {g : Fin d → v188849 k} (h : Submodule.span w367924 (Set.range g) = ⊤) :
    w591428 fun i => Equiv.addRight (g i) := by
  intro Q hQ v v' w573381
  have key : ∀ a ∈ Submodule.span w367924 (Set.range g), ∀ v, Q (v + a) ↔ Q v := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact fun v => hQ v i
    | zero => simp
    | add a b _ _ ha hb => exact fun v => by rw [← add_assoc, hb, ha]
    | smul c a _ ha => rcases (by decide : ∀ c : w367924, c = 0 ∨ c = 1) c with rfl | rfl <;> simp [ha]
  simpa [w573381] using key (v' - v) (h ▸ Submodule.mem_top) v

@[reducible] def v565515 (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val := ⟨a, Unit, fun _ => j, fun _ => φ⟩
lemma w149651 (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : (v565515 j φ).v753664 j φ :=
  ⟨(), .refl _, rfl, fun _ => rfl⟩

def w740262 (h d β ld : ℕ) : ℕ := 7 + 2 * β * h + 2 * β + h * d * ld + h
def w067778 (h d β ld : ℕ) : ℕ := h * (h + 1) + 12 + 2 * β * h + 2 * β + 2 * d * ld + 24 * β * h +
  (2 * d * (2 * β * h + 1) + 2 * β + 1) + 400404 * (4 * (w740262 h d β ld + 2))

lemma w512666 {m n l c : ℕ} (hn : 0 < n) (h : m * n = 2 ^ l) :
    v791575 m (c * n) (l + 1) ≤ 4 * (c + 2) * (2 ^ l * w553964 (2 ^ l)) := by
  rw [w553964, Nat.log_pow one_lt_two, ← h, v791575]
  have h1 : c * n + (l + 1) + 1 ≤ n * ((c + 2) * (l + 1)) := by
    have := Nat.le_mul_of_pos_left (2 * (l + 1)) hn
    nlinarith [Nat.zero_le (n * c * l)]
  calc _ ≤ m * (n * ((c + 2) * (l + 1))) * (2 * (l + 1)) ^ 2 := by gcongr; omega
    _ = _ := by ring

lemma w028071 {m c K : ℕ} (hc : 0 < c) (h1 : 3 * c ≤ K) (h2 : K ≤ m) : 2 * m ≤ K * (m / c) := by
  have h3 := Nat.lt_mul_div_succ m hc
  have h4 : 3 ≤ m / c := (Nat.le_div_iff_mul_le hc).2 (h1.trans h2)
  nlinarith [Nat.mul_le_mul_right (m / c) h1, Nat.mul_le_mul_left c h4]

lemma w608361 {m n κ K C : ℕ} (hK : 0 < K) (hC : 1 ≤ C) (h1 : 2 * m ≤ K * κ) (h2 : 2 * K ≤ n) :
    C * (m * n) / K + 2 * m ≤ C * n * κ := by
  refine Nat.le_of_mul_le_mul_left ?_ hK
  have a := Nat.mul_div_le (C * (m * n)) K
  have b := Nat.mul_le_mul_left (C * n) h1
  have c := Nat.mul_le_mul (Nat.mul_le_mul_left m h2) hC
  nlinarith
lemma v463046 {m n κ K C' E : ℕ} (hK : 0 < K) (hC : K * E ≤ C') (h1 : 2 * m ≤ K * κ) :
    C' * (m * n) / K + E * n * m ≤ C' * n * κ := by
  refine Nat.le_of_mul_le_mul_left ?_ hK
  have a := Nat.mul_div_le (C' * (m * n)) K
  have b := Nat.mul_le_mul_left (C' * n) h1
  have c := Nat.mul_le_mul_right (m * n) hC
  nlinarith

lemma w244812 {m n c : ℕ} (hn : 20 ≤ n) : m * (5 + n / 4) + 2 * (m / (4 * c)) * (c * n) ≤ m * n := by
  have a := Nat.mul_le_mul_right n (Nat.mul_div_le m (4 * c))
  have b := Nat.mul_le_mul_left m (show 2 * (5 + n / 4) ≤ n by omega)
  nlinarith

lemma w990658 (b : ℕ) : ∃ n₀, ∀ S n, 1 ≤ S → n₀ * S ^ 3 ≤ n → (S + b) * n + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4) := by
  obtain ⟨b₀, h⟩ := @w465553 Val.v509967 5 3
  refine ⟨4 * b₀ + 4 * b + 4, fun S n hS hn => le_trans ?_ (h _ ?_)⟩
  all_goals
    have h1 : S ≤ n := (Nat.le_self_pow (by omega) S).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hn)
    have h2 : 4 * b₀ + 4 * b + 4 ≤ n := (Nat.le_mul_of_pos_right _ (by positivity)).trans hn
  · have h3 : n ≤ 5 * (n / 4) + 2 := by omega
    calc _ ≤ n * n * 2 := by nlinarith [Nat.mul_le_mul_right n h1, Nat.mul_le_mul_right n h2]
      _ ≤ (5 * (n / 4) + 2) * (5 * (n / 4) + 2) * (5 * (n / 4) + 2) := by gcongr; omega
      _ = _ := by ring
  · omega

lemma w250658 {Q H G w536022 L Y X : Type} [Fintype Q] [Fintype H] [Fintype G] [Fintype w536022] [Fintype L] [Fintype Y]
    [Nonempty Q] {J z lo hi acc D a : ℕ} (v₀ : H) {fl : G → Equiv.Perm H} {B : Q → w036615 X J z} {I : Q → X → Prop}
    (hB : ∀ q, (B q).Spec lo hi acc (I q)) {toX : (H × L → F) → X} (hW : ∀ q j, w962155 Y fl toX ((B q).t j))
    (nm : w053045 J z ↪ (w536022 → F)) (h1 : lo ≤ D) (h2 : hi + z ≤ D)
    (ha : card Q * (card H + 1) + (2 * (5 + card w536022) + (card H + 1) * card L + 2 * card G * card Y) ≤ a) :
    ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.v753664 j φ → ∀ q,
      ∃ T : w862380 H G w536022 L Y, w516496 1 T.w842519 ∧ (∀ v, w516496 1 (T.w934137 v)) ∧ ∀ (w865836 : Type) [Fintype w865836] (κ : ℕ) s (x : w865836 → _),
        T.w917848 fl κ s x = (B q).v333374 lo hi j κ (I q) (fun b => toX (x b)) s := by
  choose A hA using hW
  obtain ⟨φ, w143137, w864767⟩ := w799681 (T := Q × Option H) (A := ((w559729 ⊕ w536022) ⊕ H × L) ⊕ (w559729 ⊕ w536022) ⊕ L ⊕ (Bool × G) × Y) (a := a)
    (fun t u => t.2.elim (w017924 lo hi (B t.1) (I t.1) toX nm fun i => u (.inl i))
      fun v => w749802 (B t.1) nm v₀ (A t.1) v fun i => u (.inr i)) (by simp; linarith)
  refine ⟨φ, fun v => ?_, fun V j hV q => ⟨w743424 lo hi (B q) (I q) toX nm v₀ (A q) j,
    w987486 ((w864767 V j hV (q, none)).comp (g := fun u => Sum.elim u 0) ?_) fun u => ?_,
    fun v => w987486 ((w864767 V j hV (q, some v)).comp (g := fun u => Sum.elim 0 u) ?_) fun u => ?_,
    fun w865836 _ κ s x => w982434 lo hi (B q) (I q) toX nm v₀ (A q) fl (hA q) j s x⟩⟩
  · obtain ⟨⟨q, _ | w⟩, u, e⟩ := w143137 v <;> simp only [e, Option.elim]
    · exact w688910 lo hi (B q) (I q) toX nm h1 h2 _
    · refine w031697 (B q) nm v₀ (A q) (fun j => ?_) w _
      have := (hB q).1 j
      rw [abs_le]; omega
  · rintro (i | i); exacts [w843220.v910903 _, w843220.const _]
  · simp only [w743424, Option.elim, Sum.elim_inl]
  · rintro (i | i); exacts [w843220.const _, w843220.v910903 _]
  · simp only [w743424, Option.elim, Sum.elim_inr]

lemma w949554 [V : Val] {H G X : Type} [Fintype H] [Fintype G] {l β ld J b K C C' n D j : ℕ}
    (hV : V.v364617 D j (j + 1)) {T : w862380 H G (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)}
    (hd : w516496 1 T.w842519) (w573381 : ∀ v, w516496 1 (T.w934137 v)) (v₀ : H) (i₀ : G) {fl : G → Equiv.Perm H} (hc : w591428 fl) (hβ : 0 < β)
    {B : w036615 X J (b * n)} {I : X → Prop} (hB : B.Spec ((C + b) * n) (C' * n) (C * n) I)
    {toX : (H × (Bool × Fin β) × Fin n → F) → X} (hT : ∀ (w865836 : Type) [Fintype w865836] (κ : ℕ) s (x : w865836 → _),
      T.w917848 fl κ s x = B.v333374 ((C + b) * n) (C' * n) j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i))
    (hK : w067778 (card H) (card G) β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n) (hm : n ∣ 2 ^ l)
    (hl : K * n ≤ 2 ^ l) : ∃ A : v810778.v900361.w767177 (w689164 l) H G β ld,
      v810778.v900361.w754777 D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * w553964 (2 ^ l)⟩ fl π A ∧
        ∀ s v, w101355 (K * 2 ^ l * w553964 (2 ^ l)) (A s v) := by
  unfold w067778 at hK
  obtain ⟨m, hm⟩ := hm
  have w143865 : 0 < n := by omega
  have hK0 : 0 < K := by omega
  have hH : 0 < card H := Fintype.card_pos_iff.2 ⟨v₀⟩
  replace hm : m * n = 2 ^ l := by rw [hm, mul_comm]
  have w691230 : K ≤ m := Nat.le_of_mul_le_mul_right (hm ▸ hl) w143865
  have hc' : 0 < 4 * (card H * (2 * β)) := by positivity
  have hκ := w028071 hc' (K := K) (by rw [show 3 * (4 * (card H * (2 * β))) = 24 * β * card H by ring]; omega) w691230
  have hu := w512666 (c := w740262 (card H) (card G) β ld) w143865 hm
  have hlg : 2 ^ l ≤ 2 ^ l * w553964 (2 ^ l) := Nat.le_mul_of_pos_right _ (by unfold w553964; positivity)
  let ε : Fin m × Fin n ≃ v188849 l := Fintype.equivOfCardEq (by simpa using hm)
  obtain ⟨e⟩ : Nonempty (w412838 (m / (4 * (card H * (2 * β)))) H (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n)
      (v188849 l)) := Function.Embedding.nonempty_of_card_le (by
    simpa [hm, mul_assoc] using w244812 (m := m) (n := n) (c := card H * (2 * β)) (by omega))
  have w104601 : w323743 H G (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)
      (m / (4 * (card H * (2 * β)))) (l + 1) (w740262 (card H) (card G) β ld * n) := by
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · rw [Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_div_le m _)
    · rw [Fintype.card_fin, pow_succ', ← hm]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ w143865)
    · have := Nat.le_mul_of_pos_right (card H) w143865
      have := Nat.div_le_self n 4
      simp [w740262]
      nlinarith
  have hs := Nat.mul_le_mul_right (2 ^ l * w553964 (2 ^ l)) ((Nat.add_le_add_right (Nat.le_add_left _ _) _).trans hK)
  have hs' := Nat.mul_le_mul_left (2 * card G * (2 * β * card H + 1) + 2 * β + 1) hlg
  rw [add_mul, mul_assoc 400404, ← mul_assoc K] at hs
  obtain ⟨R, r1, r2⟩ := use hV hd w573381 w104601 ε v₀ i₀ e hc hβ hB (hT _ _) hI
    (p := ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * w553964 (2 ^ l)⟩)
    (by simpa [← hm] using w608361 hK0 hC hκ hn) (le_of_eq (by simp only [← hm, Fintype.card_fin]; ring))
    (by simpa [← hm] using v463046 (n := n) hK0 hC' hκ) (by simp only [Fintype.card_fin]; omega)
  exact ⟨R, r1, fun s v => w550935 (r2 s v) (by rw [Fintype.card_fin]; omega)⟩

theorem w339272 {k d β ld b K C C' n J : ℕ} {g : Fin d → v188849 k} (hd : 0 < d) (hβ : 0 < β)
    (hg : Submodule.span w367924 (Set.range g) = ⊤) {dec : ∀ (π : Equiv.Perm (v188849 k)), DecidablePred
      fun x : v188849 k → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) => ∀ v, (x v).2 = (x (π v)).1}
    {w399631 : DecidableEq (v188849 k)} {w514551 : Fintype (v188849 k × Fin d)} {w532452 : DecidableEq (v188849 k × Fin d)}
    (h : ∀ π : Equiv.Perm (v188849 k), v092584 (fun x => @ite _ (∀ v, (x v).2 = (x (π v)).1) (dec π x) 1 0)
      (@w262327 _ (v188849 k × Fin d) Pi.instFintype w399631 w514551 w532452 _ (fun p c => cond c (p.1 + g p.2) p.1) fun _ => ld * n)
      J ((C + b) * n) (C' * n) (C * n) (b * n))
    (hK : w067778 (2 ^ k) d β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n)
    (w513829 : J + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4)) :
    ∃ φ : (Fin (K * n) → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧
      ∀ (V : Val) (D j l : ℕ), V.v753664 j φ → (C + C' + b) * n ≤ D → n ∣ 2 ^ l → K * n ≤ 2 ^ l → ∀ q : v188849 k,
        ∃ A : v810778.v900361.w767177 (w689164 l) (v188849 k) (Fin d) β ld,
          v810778.v900361.w754777 D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * w553964 (2 ^ l)⟩
            (fun i => Equiv.addRight (g i)) (· + q) A ∧ ∀ s v, w101355 (K * 2 ^ l * w553964 (2 ^ l)) (A s v) ∧
          ∀ a, w988864 j (j + 1) (A s v a) ∧ w225675 D (A s v a) ≤ 2 ^ (2 * (K * 2 ^ l * w553964 (2 ^ l))) := by
  rw [show (Pi.instFintype : Fintype (v188849 k)) = w717117 from Subsingleton.elim _ _] at h
  choose B hG hB using fun q : v188849 k => w279090 (h (.addRight q)) (le_of_eq (add_mul ..))
  let eβ : (Fin β × Fin n → F) ≃ Fin (2 ^ (β * n)) := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨w993397, hI⟩ : ∃ w993397 : ((Bool × Fin β) × Fin n → F) → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)),
      ∀ y y', (w993397 y).2 = (w993397 y').1 ↔ ∀ t i, y ((true, t), i) = y' ((false, t), i) :=
    ⟨fun y => (eβ fun p => y ((false, p.1), p.2), eβ fun p => y ((true, p.1), p.2)), fun y y' => by
      simp only [eβ.apply_eq_iff_eq, funext_iff, Prod.forall]⟩
  obtain ⟨nm⟩ : Nonempty (w053045 J (b * n) ↪ (Fin (n / 4) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [add_assoc] using w513829)
  obtain ⟨φ, w143137, w864767⟩ := w250658 (D := (C + C' + b) * n) (a := K * n) 0 hB
    (fun q j => w821625 (Y := Fin ld × Fin n) (fl := fun i => Equiv.addRight (g i)) (hG q j) (by simp) w993397) nm
    (by gcongr; omega) (by rw [← add_mul]; gcongr; omega) (by
      unfold w067778 at hK
      have w143865 : 0 < n := by omega
      have h1 := Nat.mul_le_mul_right n
        (show 2 ^ k * (2 ^ k + 1) + 12 + 2 * β * 2 ^ k + 2 * β + 2 * d * ld ≤ K by omega)
      have h2 := Nat.le_mul_of_pos_right (2 ^ k * (2 ^ k + 1)) w143865
      have h3 := Nat.div_le_self n 4
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun, ZMod.card]
      linarith)
  refine ⟨φ, w143137, fun V D j l hV hD hm hl q => ?_⟩
  have ok : (v565515 j φ).v364617 D j (j + 1) := fun _ =>
    ⟨le_rfl, j.lt_succ_self, fun v => (w143137 v).trans (by exact_mod_cast hD)⟩
  obtain ⟨T, t1, t2, w823203⟩ := w864767 _ j (w149651 j φ) q
  obtain ⟨R, r1, r2⟩ := w949554 (V := v565515 j φ) ok t1 t2 0 ⟨0, hd⟩ (w267678 hg) hβ (hB q)
    (toX := fun y v => w993397 fun l => y (v, l)) w823203 (π := (· + q))
    (fun y => forall_congr' fun v => hI _ _) (by simpa using hK) hC hC' hn hm hl
  exact ⟨R, r1, fun s v => ⟨w516496.lift' (V := v565515 j φ) (fun _ => hV) (r2 s v), fun a =>
    ⟨w516496.f670928 (V := v565515 j φ) (r2 s v) ok fun p => a p.1 p.2,
      w516496.w847700 (V := v565515 j φ) (r2 s v) ok fun p => a p.1 p.2⟩⟩⟩

end
end w357961.v810778.w047098
