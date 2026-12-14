module

public import P.M57481
public import P.M21004
public import P.M16380
import P.M82024
import P.M71802
import P.M74376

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

def w806891 {l} (𝓜 : w988684 l) (P : w110169) (k σ₁ a I n : ℕ) {w435135 : Type} [Fintype w435135] (f : (w435135 → w689164 l) → w654877) : Prop :=
  ∃ (R X Λ C w253276 : Type) (_ : Fintype R) (_ : Fintype X) (_ : Fintype Λ) (_ : Fintype C) (_ : Fintype w253276)
    (st : X → Λ → (R → F) → Option (Option (w435135 ⊕ w253276 × Bool))) (op : X → C → (R → F) → (Λ → w689164 l) → w654877)
    (w501155 : R → Option (ℕ × Bool)) (V : (R → F) → (w435135 → w689164 l) → w654877), v162585 P k f w501155 V ∧
    card R ≤ 2 ^ (a * I) * n ∧ card w253276 ≤ 2 ^ (a * I) * n ∧ 2 ^ I * card X ≤ a * n ∧
    card Λ ≤ 2 ^ (a * I) ∧ card C ≤ 2 ^ (a * I) ∧
    (∀ v i, w603024 (a * I) (2 ^ (a * I)) (st v i)) ∧ (∀ v c, w603024 (a * I) (2 ^ (a * I)) (op v c)) ∧
    (∀ v c κ, op v c κ = 1 ∨ 𝓜.w588642 Λ (op v c κ)) ∧
    (∀ κ, w767388 σ₁ w501155 κ →
      #{p : X × Λ | st p.1 p.2 κ ≠ none} + #{p : X × C | op p.1 p.2 κ ≠ 1} ≤ a * I * n ∧
      2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 κ = some (some (.inr t))} ≤ a * n) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inl o))) ∧
    (∀ κ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) ∧
    ∀ κ x, V κ x = ∑ y : w253276 → w689164 l, v777704 (∀ t, (∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w : Λ → w689164 l, v777704 (∀ i, v795985 (Sum.elim x fun t => y t.1) (st v i κ) (w i)) * ∏ c, op v c κ w

def Core (a e : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop :=
  ∀ (w493594 V : Val) (D i₀ l s I : ℕ) (p : w049791), 0 < D → w493594.Le V → w493594.v364617 D 0 i₀ → 2 ^ l ≤ s → 1 ≤ I → w493594.a + 3 ≤ 2 ^ I →
    (∀ j, i₀ ≤ j → j < i₀ + e * I → @w548497 V D j p l s ∧ @w634755 V D j p l s _ _ _ _ _ fl β ld) →
    ∃ 𝓜 : w988684 l, card 𝓜.w227138 ≤ card (@w107230 w493594) + a * I ∧ (∀ k, card (𝓜.w574571 k) ≤ w493594.a + a) ∧
      (∀ k, @w101355 V _ _ s (𝓜.base k)) ∧
      ∀ (T' T y n σ₁ : ℕ) (ε : v188849 T' × v188849 l ≃+ v188849 T) (Pl : Type) [Fintype Pl] (P : w110169), 1 ≤ y →
        card Pl ≤ y → n = (w493594.a + 3) ^ 2 * y * 2 ^ T' → (w493594.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
        2 ^ (a * I) * σ₁ ≤ n → D ≤ P.w196953.D → P.i₀ = i₀ → P.w196953.Flat i₀ (i₀ + e * I) P.h →
        P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.w196953.s ≤ P.h →
        p.w077896 P.h (P.Q * (2 ^ (a * I) * n)) P.σ →
        ∀ f : (v188849 T → Pl → F) → w654877, @w851932 w493594 _ _ y f → w806891 𝓜 P (e * I) σ₁ a I n
          fun x : Pl × v188849 T' → w689164 l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma w116267 {p : w110169} {k : ℕ} {X R : Type} [Fintype X] [Fintype R] {f : X → w654877}
    {w501155 : R → Option (ℕ × Bool)} {V : (R → F) → X → w654877} (H : v162585 p k f w501155 V) (he : ∀ κ x, w988864 0 (p.i₀ + k) (V κ x))
    (k' : ℕ) (hF : p.w196953.Flat p.i₀ (p.i₀ + (k + k')) p.h) : v162585 p (k + k') f w501155 V := by
  induction k' with
  | zero => exact H
  | succ n ih =>
    exact (ih ⟨hF.1, hF.2.1, fun j h1 h2 => hF.2.2 j h1 (by omega)⟩).v125779 hF fun κ x => (he κ x).mono le_rfl (by omega)

private lemma v524025 {l D₀ w097175 z k k' km σ₁ w840110 nR N K w370372 s B B' a I n : ℕ} [Fact (2 ≤ z)] {𝓜 : w988684 l} {w493594 : Val}
    {h : w307276 𝓜 w493594} {w435135 D : Type} [Fintype w435135] [Fintype D] {Γ : v479324 (Fin z) z} {P : w110169} {p : w049791}
    {f : (w435135 → w689164 l) → w654877}
    (H : w418758 ⟨w155686 h D₀ w097175, w435135, z, Γ, P, p, k, km, σ₁, w840110, f⟩ 0 D nR N K w370372 s (B / 2 ^ I) ((B' / 2 ^ I) ^ 2))
    (hF : P.w196953.Flat P.i₀ (P.i₀ + (k + k')) P.h) (h1 : nR ≤ 2 ^ (a * I) * n) (h2 : card D * (B * z) ≤ 2 ^ (a * I) * n)
    (h3 : B ≤ a * n) (h4 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)) (h5 : N + 4 * B' ≤ a * I * n)
    (w911673 : 2 * B' ≤ a * n) : w806891 𝓜 P (k + k') σ₁ a I n f := by
  obtain ⟨X, _, _, π, Ψ, a1, -, ⟨R, Λ, _, _, cl, m, w501155, V, a2, hR, ⟨C, _, st, op, w747348, w583709, w462446, w810668, w623347, w355749, w331617, w709898⟩,
    a3, -, w560602⟩, w531508⟩ := H
  dsimp only at *
  have c0 : Γ.v115716 0 = Γ.S + 1 := by simp [v479324.v115716]
  have w915672 : Γ.v115716 0 ≤ 2 ^ (a * I) := by omega
  have w905775 : z ^ (0 + 2) ≤ 2 ^ (a * I) := le_of_add_le_right h4
  have c1 : 2 ^ I * card X ≤ B := by
    rw [le_div_iff₀' (by positivity)] at a1
    exact_mod_cast a1
  have c2 : ∀ κ, w767388 σ₁ w501155 κ → 2 ^ I * ∑ k, ∑ o, m k o κ ≤ B' := fun κ hκ =>
    w917065 (w560602 κ hκ) (by exact_mod_cast w531508)
  have he : ∀ κ x, w988864 0 (P.i₀ + k) (V κ x) := fun κ x => w709898 κ x ▸ w988864.v078602 fun a _ =>
    (w988864.v227210 fun v _ => (w849728.v777704 _).f670928.mul (w988864.v227210 fun j _ => (w623347 v j κ).2.1 _)).mul (w849728.v777704 _).f670928
  refine ⟨R, X, Λ ⊕ D × Bool × Fin z, C ⊕ D × Bool × Fin z, D × X × Fin z, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun v i κ => w260015.w263702 π (m · · κ) (st · · κ) v i,
    fun v j κ => w260015.w676997 π cl (m · · κ) (op · · κ) v j, w501155, V, w116267 hR he k' hF, a2.trans h1, le_trans ?_ h2,
    c1.trans h3, by simp; omega, by simp; omega, ?_, ?_, ?_, fun κ hκ => ⟨?_, ?_⟩,
    fun κ o => w260015.w975831 _ _ _ (w331617 κ o), fun κ t => w260015.w776079 .., fun κ x => (w709898 κ x).trans ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    gcongr
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans c1
  · rintro v (i | i)
    exacts [(v129527.map (w462446 v i) (Option.map (·.map Sum.inl))).w619834 w915672 w915672,
      (v129527.map (a3 ..) (w260015.w356679 π w435135 v i)).w619834 w905775 w915672]
  · rintro v (i | i)
    exacts [(v129527.map (w810668 v i) fun f (w : _ ⊕ _ → _) => f fun i => w (.inl i)).w619834 w915672 w915672,
      (v129527.map (a3 ..) (w260015.w769869 cl (w689164 l) i)).w619834 w905775 w915672]
  · rintro v (i | i) κ
    · exact ((w623347 v i κ).w876644 fun j => some (Sum.inl j)).1
    · simp only [w260015.w676997, w260015.w769869, Sum.elim_inr]
      split_ifs
      exacts [(w844286.eq (D := D₀) (w097175 := w097175) (i := 0) h ..).1, .inl rfl]
  · have w456038 := (Nat.le_mul_of_pos_left _ (by positivity)).trans (c2 κ hκ)
    have w475049 := w260015.v708517 π cl (m · · κ) (st · · κ) (op · · κ)
    have w303567 := w355749 κ hκ
    rw [← w831099, ← w831099]
    exact w475049.trans (by omega)
  · rw [← w831099]
    refine (Nat.mul_le_mul_left _ (w260015.w319125 π (m · · κ) (st · · κ))).trans ?_
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left 2 (c2 κ hκ)).trans w911673
  · exact w260015.v080867 π cl (m · · κ) (st · · κ) (op · · κ) x

private lemma w497879 {hyp : w441728 → w049791 → ℕ → Prop} {D : Type} [Fintype D] {c f e a : ℕ} (hD : 4 ≤ card D)
    (h : w565168 hyp D c f e) (a1 : (c + 3) * (2 * c + 2 * card D + 20) ≤ a) (a2 : (5 * c + 1) * (card D * 2) ≤ a)
    (a3 : c + f ≤ a) {l s I : ℕ} {𝓜 : w988684 l} {w493594 : Val} (hM : w307276 𝓜 w493594) {p : w049791} {P : w110169}
    (hV : w493594.v364617 P.w196953.D 0 P.i₀) (hs : 2 ^ l ≤ s) (hI : 1 ≤ I) (hα : w493594.a + 3 ≤ 2 ^ I)
    (hg : ∀ j, P.i₀ ≤ j → j < P.i₀ + (e + 1) * I → hyp (w155686 hM P.w196953.D (2 * s)) p j) {T' T y n σ₁ : ℕ}
    (ε : v188849 T' × v188849 l ≃+ v188849 T) {Pl : Type} [Fintype Pl] (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hn : n = (w493594.a + 3) ^ 2 * y * 2 ^ T') (hT : (w493594.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') (hσ : 2 ^ (a * I) * σ₁ ≤ n)
    (hF : P.w196953.Flat P.i₀ (P.i₀ + (e + 1) * I) P.h)
    (hc : P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.w196953.s ≤ P.h)
    (hp : p.w077896 P.h (P.Q * (2 ^ (a * I) * n)) P.σ) {φ : (v188849 T → Pl → F) → w654877} (hφ : @w851932 w493594 _ _ y φ) :
    w806891 𝓜 P ((e + 1) * I) σ₁ a I n fun x : Pl × v188849 T' → w689164 l => φ fun g q => x (q, (ε.symm g).1) (ε.symm g).2 := by
  obtain ⟨z, S⟩ : ∃ z, w991617 c (card D) a I z := ⟨_, v818318 hI a1⟩
  have : Fact (2 ≤ z) := ⟨S.two⟩
  obtain ⟨s', rfl, hs'⟩ := w654594 a3 (Nat.le_add_left ..) hy hT
  obtain ⟨B, hB⟩ : ∃ B, B = card D * (2 * n) := ⟨_, rfl⟩
  have scale : ∀ {t u}, t ≤ 2 ^ (a * I) → u = t * n → u ≤ 2 ^ (a * I) * n := fun h e =>
    e.trans_le (Nat.mul_le_mul_right _ h)
  have w277002 : 0 + c * I * B * z ≤ 2 ^ (a * I) * n := scale S.index (by rw [hB]; ring)
  have w747348 : c ^ (I + 1) * B * (z + z ^ c) ≤ 2 ^ (a * I) * n := scale S.cells (by rw [hB]; ring)
  have w583709 : c * 2 ^ I * (z * σ₁) ≤ B :=
    calc c * 2 ^ I * (z * σ₁) = c * 2 ^ I * z * σ₁ := by ring
      _ ≤ n := (Nat.mul_le_mul_right _ S.w797592).trans hσ
      _ ≤ B := by rw [hB]; nlinarith
  have w462446 : card D * (B * z) ≤ 2 ^ (a * I) * n := scale S.tags (by rw [hB]; ring)
  have w568829 : (e + 1) * I = 0 + e * I + I := by ring
  obtain ⟨Γ, hΓ, H⟩ := h I (w101306 hM P.w196953.D (2 * s) z P p ((e + 1) * I) σ₁ (2 ^ (a * I) * n) _) _ _ _ _ s' B
    ⟨rfl, hF, hc, hp⟩ hg (w568829.ge.trans' (Nat.le_add_right ..)) (S.load _ hα) hs' w277002 w747348 w583709
    (w027661 hM (Nat.mul_le_mul_left 2 hs) (hα.trans S.arity) hV hD ε hy hP hφ (hn ▸ hB))
  have w810668 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I) := le_trans (by gcongr) S.last
  rw [← Nat.cast_mul] at H
  rw [w568829] at hF ⊢
  have hB' : B = card D * 2 * n := by rw [hB]; ring
  refine v524025 (h := hM) H hF w277002 w462446 ?_ w810668 ?_ ?_
  all_goals
    rw [hB']
    generalize card D * 2 = d at a2
  · exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (by omega)).trans a2)
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a2))
    linarith [Nat.mul_le_mul_left (d * n) hI, Nat.mul_le_mul_left (c * (d * n)) hI]
  · refine le_trans ?_ (Nat.mul_le_mul_right _ a2)
    rw [mul_assoc, add_mul, mul_assoc]
    omega

theorem v537254 (hR : w058635) (C : ℕ) : ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (v188849 k))
    (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
    ∃ a e, 1 ≤ a ∧ 1 ≤ e ∧ Core a e fl β ld := by
  obtain ⟨n, k₀, h⟩ := hR C
  refine ⟨n, k₀, fun k hk G _ fl β ld g1 g2 w731638 w969539 => ?_⟩
  obtain ⟨D, _, c, f, e, hD, h⟩ := h k hk G fl β ld g1 g2 w731638 w969539
  obtain ⟨a, a1, a2, a3, w560602, w531508⟩ : ∃ a, (c + 3) * (2 * c + 2 * card D + 20) ≤ a ∧ (5 * c + 1) * (card D * 2) ≤ a ∧
      c + f + 1 ≤ a ∧ (e + 1) * (16 + 3 * card (v188849 k) ^ 2) ≤ a ∧
      16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card (v188849 k))) ≤ a := by
    have key : ∀ t₁ t₂ t₃ t₄ t₅ : ℕ, ∃ a, t₁ ≤ a ∧ t₂ ≤ a ∧ t₃ ≤ a ∧ t₄ ≤ a ∧ t₅ ≤ a := fun t₁ t₂ t₃ t₄ t₅ =>
      ⟨t₁ + t₂ + t₃ + t₄ + t₅, by omega⟩
    exact key ..
  refine ⟨a, e + 1, by omega, by omega, fun w493594 V D₀ i₀ l s I p w341762 hle hV hs hI hα hg => ?_⟩
  obtain ⟨𝓜, hM, m1, w066881, w894543, w258653⟩ := w333696 fl β ld w341762 hle hs hg
  refine ⟨𝓜, m1.trans (Nat.add_le_add_left ?_ _), fun k => (w066881 k).trans (Nat.add_le_add_left w531508 _), w894543, ?_⟩
  · rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ w560602
  rintro T' T y n σ₁ ε Pl _ P hy hP hn hT hσ w758293 rfl hF hc hp φ hφ
  exact w497879 hD h a1 a2 (by omega) hM
    (fun t => ⟨(hV t).1, (hV t).2.1, fun v => ((hV t).2.2 v).trans (Nat.cast_le.2 w758293)⟩) hs hI hα (w258653 _ w758293) ε hy hP
    hn hT hσ hF hc hp hφ

end
end w357961.v810778.v900361
