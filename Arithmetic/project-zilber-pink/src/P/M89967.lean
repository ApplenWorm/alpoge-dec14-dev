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

def w806891 {l} (𝓜 : w988684 l) (P : w110169) (k σ₁ a I n : ℕ) {w435135 : Type} [Fintype w435135]
    (f : (w435135 → w689164 l) → w654877) : Prop :=
  ∃ (R X Λ C w253276 : Type) (_ : Fintype R) (_ : Fintype X) (_ : Fintype Λ) (_ : Fintype C)
    (_ : Fintype w253276)
    (st : X → Λ → (R → F) → Option (Option (w435135 ⊕ w253276 × Bool)))
    (op : X → C → (R → F) → (Λ → w689164 l) → w654877)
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
    ∀ κ x, V κ x = ∑ y : w253276 → w689164 l,
      v777704 (∀ t, (∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w : Λ → w689164 l, v777704 (∀ i, v795985 (Sum.elim x fun t => y t.1) (st v i κ) (w i)) *
        ∏ c, op v c κ w

def Core (a e : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld : ℕ) : Prop :=
  ∀ (w493594 V : Val) (D i₀ l s I : ℕ) (p : w049791), 0 < D → w493594.Le V → w493594.v364617 D 0 i₀ → 2 ^ l ≤ s → 1 ≤ I →
      w493594.a + 3 ≤ 2 ^ I →
    (∀ j, i₀ ≤ j → j < i₀ + e * I → @w548497 V D j p l s ∧ @w634755 V D j p l s _ _ _ _ _ fl β ld) →
    ∃ 𝓜 : w988684 l, card 𝓜.w227138 ≤ card (@w107230 w493594) + a * I ∧ (∀ k, card (𝓜.w574571 k) ≤ w493594.a + a) ∧
      (∀ k, @w101355 V _ _ s (𝓜.base k)) ∧
      ∀ (T' T y n σ₁ : ℕ) (ε : v188849 T' × v188849 l ≃+ v188849 T) (Pl : Type) [Fintype Pl] (P : w110169),
        1 ≤ y →
        card Pl ≤ y → n = (w493594.a + 3) ^ 2 * y * 2 ^ T' → (w493594.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
        2 ^ (a * I) * σ₁ ≤ n → D ≤ P.w196953.D → P.i₀ = i₀ → P.w196953.Flat i₀ (i₀ + e * I) P.h →
        P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.w196953.s ≤ P.h →
        p.w077896 P.h (P.Q * (2 ^ (a * I) * n)) P.σ →
        ∀ f : (v188849 T → Pl → F) → w654877, @w851932 w493594 _ _ y f → w806891 𝓜 P (e * I) σ₁ a I n
          fun x : Pl × v188849 T' → w689164 l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma w116267 {p : w110169} {k : ℕ} {X R : Type} [Fintype X] [Fintype R] {f : X → w654877}
    {w501155 : R → Option (ℕ × Bool)} {V : (R → F) → X → w654877} (H : v162585 p k f w501155 V)
    (he : ∀ κ x, w988864 0 (p.i₀ + k) (V κ x))
    (k' : ℕ) (hF : p.w196953.Flat p.i₀ (p.i₀ + (k + k')) p.h) : v162585 p (k + k') f w501155 V := by
  induction k' with
  | zero => exact H
  | succ k' ih =>
    exact (ih (hF.v121055 le_rfl (by omega) (by omega))).v125779 (hF.v121055 le_rfl (by omega) (by omega))
      fun κ x => (he κ x).mono le_rfl (by omega)

private lemma v524025 {l D₀ w097175 z k k' km σ₁ w840110 nR N K w370372 s B B' a I n : ℕ} [Fact (2 ≤ z)] {𝓜 : w988684 l}
    {w493594 : Val}
    {h : w307276 𝓜 w493594} {w435135 D : Type} [Fintype w435135] [Fintype D] {Γ : v479324 (Fin z) z} {P : w110169}
    {p : w049791}
    {f : (w435135 → w689164 l) → w654877}
    (H : w418758 ⟨w155686 h D₀ w097175, w435135, z, Γ, P, p, k, km, σ₁, w840110, f⟩ 0 D nR N K w370372 s (B / 2 ^ I)
      ((B' / 2 ^ I) ^ 2))
    (hF : P.w196953.Flat P.i₀ (P.i₀ + (k + k')) P.h) (h1 : nR ≤ 2 ^ (a * I) * n)
    (h2 : card D * (B * z) ≤ 2 ^ (a * I) * n)
    (h3 : B ≤ a * n) (h4 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I))
    (h5 : N + 4 * B' ≤ a * I * n)
    (w911673 : 2 * B' ≤ a * n) : w806891 𝓜 P (k + k') σ₁ a I n f := by
  obtain ⟨X, _, _, π, Ψ, hX, -, ⟨R, Λ, _, _, cl, m, w501155, V, hR, w627135,
    ⟨C, _, st, op, hΛ, hC, hst, w825371, w552858, hN, w708448, hV⟩, hm, -, hΨ⟩, w186444⟩ := H
  have w240261 : Γ.v115716 0 = Γ.S + 1 := by simp [v479324.v115716]
  rw [w240261] at hΛ hC
  rw [le_div_iff₀ (by positivity)] at hX
  have hX2 : 2 ^ I * card X ≤ B := by exact_mod_cast (by linarith : (2 ^ I * card X : ℝ) ≤ B)
  have hs0 : Γ.v115716 0 ≤ 2 ^ (a * I) := by omega
  have hz2 : z ^ 2 ≤ 2 ^ (a * I) := by omega
  have he : ∀ κ x, w988864 0 (P.i₀ + k) (V κ x) := fun κ x => by
    rw [hV]
    exact w988864.v078602 fun a _ => (w988864.v227210 fun v _ => (w849728.v777704 _).f670928.mul
      (w988864.v227210 fun j _ => (show w844286 𝓜 D₀ w097175 _ _ _ from w552858 v j κ).2.1 _)).mul (w849728.v777704 _).f670928
  refine ⟨R, X, Λ ⊕ D × Bool × Fin z, C ⊕ D × Bool × Fin z, D × X × Fin z, inferInstance,
      inferInstance,
    inferInstance, inferInstance, inferInstance, fun v i κ => w260015.w263702 π (m · · κ) (st · · κ) v i,
    fun v c κ => w260015.w676997 π cl (m · · κ) (op · · κ) v c, w501155, V, w116267 w627135 he k' hF,
    hR.trans h1,
    by simpa using (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right z
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hX2))).trans h2, hX2.trans h3,
    by simp; omega, by simp; omega, ?_, ?_, ?_, ?_, fun κ o => w260015.w975831 _ _ _ (w708448 κ o),
    fun κ t => w260015.w776079 _ _ _ t, fun κ x => (hV κ x).trans (w260015.v080867 ..)⟩
  · rintro v (i | i)
    exacts [((hst v i).map fun o => o.map (·.map Sum.inl)).w619834 hs0 hs0,
      ((hm i.1 _).map (w260015.w356679 π w435135 v i)).w619834 hz2 hs0]
  · rintro v (j | i)
    exacts [((w825371 v j).map fun g (w : Λ ⊕ D × Bool × Fin z → w689164 l) => g (w ∘ Sum.inl)).w619834 hs0 hs0,
        ((hm i.1 _).map (w260015.w769869 cl (w689164 l) i)).w619834 hz2 hs0]
  · rintro v (j | i) κ
    exacts [(w844286.w876644 (show w844286 𝓜 D₀ w097175 _ _ _ from w552858 v j κ)
      fun i => some (Sum.inl i : Λ ⊕ D × Bool × Fin z)).1, by
      show w260015.w769869 cl (w689164 l) i _ = 1 ∨ 𝓜.w588642 _ (w260015.w769869 cl (w689164 l) i _)
      unfold w260015.w769869; split_ifs
      exacts [(w844286.eq (D := 0) (w097175 := 0) (i := 0) h _ _).1, .inl rfl]]
  · intro κ hκ
    have hl := w917065 (hΨ κ hκ) w186444
    have c1 := w260015.v708517 (z := z) π cl (m · · κ) (st · · κ) (op · · κ)
    have c2 := w260015.w319125 (z := z) π (m · · κ) (st · · κ)
    rw [w831099, w831099] at c1
    rw [w831099] at c2
    refine ⟨(c1.trans (Nat.add_le_add (hN κ hκ) (Nat.mul_le_mul_left 4
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hl)))).trans h5, ?_⟩
    convert (Nat.mul_le_mul_left (2 ^ I) c2).trans
      (by rw [mul_left_comm]; omega : 2 ^ I * (2 * ∑ k, ∑ o, m k o κ) ≤ a * n)

private lemma w497879 {hyp : w441728 → w049791 → ℕ → Prop} {D : Type} [Fintype D] {c f e a : ℕ}
    (hD : 4 ≤ card D)
    (h : w565168 hyp D c f e) (a1 : (c + 3) * (2 * c + 2 * card D + 20) ≤ a)
    (a2 : (5 * c + 1) * (card D * 2) ≤ a)
    (a3 : c + f ≤ a) {l s I : ℕ} {𝓜 : w988684 l} {w493594 : Val} (hM : w307276 𝓜 w493594) {p : w049791} {P : w110169}
    (hV : w493594.v364617 P.w196953.D 0 P.i₀) (hs : 2 ^ l ≤ s) (hI : 1 ≤ I) (hα : w493594.a + 3 ≤ 2 ^ I)
    (hg : ∀ j, P.i₀ ≤ j → j < P.i₀ + (e + 1) * I → hyp (w155686 hM P.w196953.D (2 * s)) p j)
    {T' T y n σ₁ : ℕ}
    (ε : v188849 T' × v188849 l ≃+ v188849 T) {Pl : Type} [Fintype Pl] (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hn : n = (w493594.a + 3) ^ 2 * y * 2 ^ T') (hT : (w493594.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T')
    (hσ : 2 ^ (a * I) * σ₁ ≤ n)
    (hF : P.w196953.Flat P.i₀ (P.i₀ + (e + 1) * I) P.h)
    (hc : P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.w196953.s ≤ P.h)
    (hp : p.w077896 P.h (P.Q * (2 ^ (a * I) * n)) P.σ) {φ : (v188849 T → Pl → F) → w654877}
    (hφ : @w851932 w493594 _ _ y φ) :
    w806891 𝓜 P ((e + 1) * I) σ₁ a I n
      fun x : Pl × v188849 T' → w689164 l => φ fun g q => x (q, (ε.symm g).1) (ε.symm g).2 := by
  have S := v818318 (d := card D) hI a1
  generalize 2 ^ ((c + 3) * I) = z at S
  haveI : Fact (2 ≤ z) := ⟨S.two⟩
  obtain ⟨s', rfl, hY⟩ := w654594 (α := w493594.a + 3) a3 (by omega) hy hT
  obtain ⟨B, hB⟩ : ∃ B, B = card D * (2 * n) := ⟨_, rfl⟩
  have f1 : c * I * B * z ≤ 2 ^ (a * I) * n := by rw [hB]; linarith [Nat.mul_le_mul_right n S.index]
  have f2 : c ^ (I + 1) * B * (z + z ^ c) ≤ 2 ^ (a * I) * n := by
    rw [hB]; linarith [Nat.mul_le_mul_right n S.cells]
  have w207706 : c * 2 ^ I * (z * σ₁) ≤ B := by
    rw [hB]; linarith [Nat.mul_le_mul_right σ₁ S.w797592, Nat.mul_le_mul_right (2 * n) hD]
  have w816711 : card D * (B * z) ≤ 2 ^ (a * I) * n := by
    rw [hB]; linarith [Nat.mul_le_mul_right n S.tags]
  have w158765 : (5 * c + 1) * B ≤ a * n := by rw [hB]; linarith [Nat.mul_le_mul_right n a2]
  obtain ⟨Γ, hΓ, H⟩ := h I (w101306 hM P.w196953.D (2 * s) z P p ((e + 1) * I) σ₁ (2 ^ (a * I) * n) _)
    _ _ _ _ _ _
    ⟨rfl, hF, hc, hp⟩ hg (show 0 + e * I ≤ (e + 1) * I by rw [Nat.succ_mul]; omega) (S.load _ hα) hY
    ((zero_add _).trans_le f1) f2 w207706 (w027661 hM (by omega) (hα.trans S.arity) hV hD ε hy hP hφ
      (by rw [hB, hn]))
  rw [← Nat.cast_mul] at H
  have key : B + c * I * B + 4 * (c * B) ≤ (5 * c + 1) * B * I := by
    obtain ⟨I', rfl⟩ : ∃ I', I = I' + 1 := ⟨I - 1, by omega⟩
    linarith [Nat.zero_le (c * I' * B), Nat.zero_le (I' * B)]
  rw [show (e + 1) * I = 0 + e * I + I by ring] at hF ⊢
  exact v524025 (h := hM) (z := z) (k' := I) (B' := c * B) H hF ((zero_add _).trans_le f1) w816711
    (by linarith [Nat.zero_le (c * B)])
    ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hΓ _) _) _).trans S.last)
    (key.trans (by linarith [Nat.mul_le_mul_right I w158765])) (by linarith [Nat.zero_le (c * B)])

theorem v537254 (hR : w058635) (C : ℕ) : ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G]
    (fl : G → Equiv.Perm (v188849 k)) (β ld : ℕ),
    0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
    ∃ a e, 1 ≤ a ∧ 1 ≤ e ∧ Core a e fl β ld := by
  obtain ⟨n, k₀, hk⟩ := hR C
  refine ⟨n, k₀, fun k hk₀ G _ fl β ld hG w875819 hβ w760782 => ?_⟩
  obtain ⟨D, _, c, f, e, hD, hS⟩ := hk k hk₀ G fl β ld hG w875819 hβ w760782
  refine ⟨(c + 3) * (2 * c + 2 * card D + 20) + (5 * c + 1) * (card D * 2) + (c + f) +
      (e + 1) * (16 + 3 * card (v188849 k) ^ 2) +
      (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card (v188849 k)))),
    e + 1, Nat.one_le_iff_ne_zero.2 (by positivity), by omega, ?_⟩
  intro w493594 V D₀ i₀ l s I p w341762 hle w021286 hs hI hα hg
  obtain ⟨𝓜, hM, h1, h2, h3, h4⟩ := w333696 fl β ld w341762 hle hs hg
  refine ⟨𝓜, h1.trans (Nat.add_le_add_left ?_ _), fun k => (h2 k).trans (by omega), h3, ?_⟩
  · rw [mul_right_comm]; exact Nat.mul_le_mul_right _ (by omega)
  intro T' T y n σ₁ ε Pl _ P hy hP hn hT hσ w758293 hi hF hc hp φ hφ
  subst hi
  exact w497879 hD hS (by omega) (by omega) (by omega) hM
    (fun t => ⟨(w021286 t).1, (w021286 t).2.1, fun v => ((w021286 t).2.2 v).trans (by exact_mod_cast w758293)⟩)
    hs hI hα
    (h4 _ w758293) ε hy hP hn hT hσ hF hc hp hφ

end
end w357961.v810778.v900361
