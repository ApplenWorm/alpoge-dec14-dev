module

public import P.M53093
public import P.M89967
import P.M12642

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

open v900361

def w305226 {w435135 w253276 w236689 w046264 w812906 : Type} [Fintype w253276] [Fintype w236689] {l : ℕ}
    (E : (w046264 ⊕ w812906 × v188849 l → F) → w654877)
    (w222901 : w236689 → w046264 → F) (tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)) (v : (w435135 → w689164 l) → w654877) : Prop :=
  (∀ o, ∃! s : w236689 × w812906, tg s.1 s.2 = some (.inl o)) ∧
  (∀ t, (∀ b, ∃! s : w236689 × w812906, tg s.1 s.2 = some (.inr (t, b))) ∨ ∀ b j s, tg j s ≠ some
      (.inr (t, b))) ∧
  ∀ x, v x = ∑ y : w253276 → w689164 l, v777704 (∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) → y t = 0) *
    ∏ j, E (Sum.elim (w222901 j) fun p => (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)

def w174955 {w435135 w253276 w236689 w046264 w812906 w268332 w534253 : Type} (w809109 : Option w435135 → w268332 → F) (w364621 : Option w253276 → w534253 → F)
    (w222901 : w236689 → w046264 → F)
    (tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)) (y : w236689 × (w046264 ⊕ w812906 × (w268332 ⊕ w534253 ⊕ Unit))) : F :=
  y.2.elim (w222901 y.1) fun z => z.2.elim (w809109 ((tg y.1 z.1).bind Sum.getLeft?)) (Sum.elim
    (w364621 (((tg y.1 z.1).bind Sum.getRight?).map Prod.fst)) fun _ =>
      v777704 (((tg y.1 z.1).bind Sum.getRight?).map Prod.snd = some true))

def v149832 (P : w110169) (k σ₁ nR w905124 G q₀ u : ℕ) (w730013 : Bool → ℕ) {w435135 w046264 w812906 : Type} [Fintype w435135]
    [Fintype w812906] {l : ℕ}
    (E : (w046264 ⊕ w812906 × v188849 l → F) → w654877) (f : (w435135 → w689164 l) → w654877) : Prop :=
  ∃ (R w253276 : Type) (_ : Fintype R) (_ : Fintype w253276) (w501155 : R → Option (ℕ × Bool))
      (V : (R → F) → (w435135 → w689164 l) → w654877),
    v162585 P k f w501155 V ∧ card R ≤ nR ∧ card w253276 ≤ nR ∧
    ∀ (w641148 : Bool) (w236689 w268332 w534253 : Type) [Fintype w236689] [Fintype w268332] [Fintype w534253]
        (w809109 : Option w435135 ↪ (w268332 → F))
      (w364621 : Option w253276 ↪ (w534253 → F)) (N q σ : ℕ), w809109 none = 0 → w364621 none = 0 → w730013 w641148 ≤ card w236689
               → card w236689 * u ≤ N →
      q₀ + card w268332 + card w534253 + σ ≤ q → 2 * N ≤ 2 ^ σ → q₀ ≤ 2 ^ σ →
      ∃ (w222901 : (R → F) → w236689 → w046264 → F) (tg : (R → F) → w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)),
        w523590 (N * q ^ 1020) (fun κ => w174955 w809109 w364621 (w222901 κ) (tg κ)) ∧
        (∀ κ, w767388 σ₁ w501155 κ → G * #{s : w236689 × w812906 | ∃ t, tg κ s.1 s.2 = some (.inr t)} ≤ w905124) ∧
        ∀ κ, w641148 = true ∨ w767388 σ₁ w501155 κ → w305226 E (w222901 κ) (tg κ) (V κ)

private def w699027 {w435135 w253276 w268332 w534253 : Type} (w809109 : Option w435135 → w268332 → F) (w364621 : Option w253276 → w534253 → F)
    (o : Option (w435135 ⊕ w253276 × Bool)) : w268332 ⊕ w534253 ⊕ Unit → F :=
  Sum.elim (w809109 (o.bind Sum.getLeft?)) (Sum.elim (w364621 ((o.bind Sum.getRight?).map Prod.fst)) fun _ =>
    v777704 ((o.bind Sum.getRight?).map Prod.snd = some true))

private lemma w021091 {w435135 w253276 w268332 w534253 : Type} {w809109 : Option w435135 → w268332 → F} {w364621 : Option w253276 → w534253 → F}
    (hL : w809109 none = 0) (hw : w364621 none = 0) : w699027 w809109 w364621 none = 0 := by
  funext z; rcases z with z | z | z <;> simp [w699027, hL, hw, w689352]

private lemma w704545 {w435135 w253276 w236689 w046264 w812906 w268332 w534253 : Type} (w809109 : Option w435135 → w268332 → F)
    (w364621 : Option w253276 → w534253 → F)
    (w222901 : w236689 → w046264 → F) (tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)) :
    w174955 w809109 w364621 w222901 tg = fun y => y.2.elim (w222901 y.1) fun z => w699027 w809109 w364621 (tg y.1 z.1) z.2 := rfl

private lemma w548067 {l a w091031 J M γ : ℕ} {𝓜 : w988684 l} (e : ∀ k, 𝓜.w574571 k ↪ Fin (a + 1))
    {cd : 𝓜.w227138 → Fin w091031 → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    {X Λ C w435135 w253276 w236689 : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype w253276] [Fintype w236689]
    {st : X → Λ → Option (Option (w435135 ⊕ w253276 × Bool))} {op : X → C → (Λ → w689164 l) → w654877}
        {v : (w435135 → w689164 l) → w654877}
    (h : w733118.w911346 γ st op w236689 J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0)
    (w825371 : ∀ v c, op v c = 1 ∨ 𝓜.w588642 Λ (op v c))
        (w660186 : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (w111155 : ∀ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i ≠ some (some (.inr (t, b))))
    (w573381 : ∀ x, v x = ∑ y : w253276 → w689164 l, v777704
             (∀ t, (∀ b v i, st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, w733118.w235429 st op (Sum.elim x fun t => y t.1) v) :
    w305226 (w647542 e cd J M γ) (w733118.w223229 (w236689 := w236689) e cd γ st op cl) (w733118.w464543 γ st op) v := by
  refine ⟨fun o => w733118.w484658 h (w660186 o), fun t => (w111155 t).imp
    (fun h' b => w733118.w484658 h (h' b)) fun h' b => (w733118.w070973 h _).2 (h' b),
    fun x => ?_⟩
  simp_rw [w573381, w733118.w070973 h, w733118.w017265 e cd h hl hc h0 hγ w825371]

private lemma w461000 {l a I n γ : ℕ} (hG : γ ≤ 2 ^ I) {X Λ C w435135 w253276 : Type} [Fintype X]
    [Fintype Λ] [Fintype C]
    [Fintype w435135] {st : X → Λ → Option (Option (w435135 ⊕ w253276))} {op : X → C → (Λ → w689164 l) → w654877}
    (hX : 2 ^ I * card X ≤ a * n) (w660186 : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (h1 : #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} ≤ a * I * n)
    (h2 : 2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} ≤ a * n) :
    ∑ v, (γ * (1 + v990159 (w733118.w345438 st op v true)) + v990159 (w733118.w345438 st op v false)) ≤
      a * (I + 2) * n + γ * card w435135 := by
  have := w733118.w577799 w660186
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, w733118.w893722, w733118.w147207, sum_const,
    card_univ, smul_eq_mul, mul_one]
  nlinarith [Nat.mul_le_mul_left γ this, (Nat.mul_le_mul_right _ hG).trans hX,
      (Nat.mul_le_mul_right _ hG).trans h2]

theorem w757148 {l a a' w091031 I n₀ k σ₁ J M γ : ℕ} {𝓜 : w988684 l} {P : w110169}
    (e : ∀ k, 𝓜.w574571 k ↪ Fin (a' + 1))
    {cd : 𝓜.w227138 → Fin w091031 → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) {w435135 : Type} [Fintype w435135]
    {f : (w435135 → w689164 l) → w654877} (h : w806891 𝓜 P k σ₁ a I n₀ f) (w513829 : J = a * I + 1) (hγ : 1 ≤ γ)
        (hG : γ ≤ 2 ^ I)
    (h1 : J ≤ M) (w730013 : Bool → ℕ)
        (h2 : 2 * (a * (I + 2) * n₀ + γ * card w435135) ≤ w730013 false * (2 ^ M * γ))
    (h3 : 16 * a * 2 ^ (a * I) * n₀ ≤ w730013 true * 2 ^ M) :
    v149832 P k σ₁ (2 ^ (a * I) * n₀) (a * n₀) (2 ^ I)
        (10 ^ 5 + 4 * 2 ^ J * γ + w091031 + (a' + 1) * (l + J)) (2 ^ M) w730013
      (w647542 e cd J M γ) f := by
  obtain ⟨R, X, Λ, C, w253276, _, _, _, _, _, st, op, w501155, V, hR, hcR, w137398, hX, hΛ, hC, hst, w825371, w878216,
    hgd, w660186, w111155, hV⟩ := h
  refine ⟨R, w253276, inferInstance, inferInstance, w501155, V, hR, hcR, w137398,
    fun w641148 w236689 w268332 w534253 _ _ _ w809109 w364621 N q σ hL hw hcap hN hq hσ hq₀ => ?_⟩
  have w093696 : card X ≤ a * n₀ := le_trans (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow) hX
  have w512847 : 0 < 2 ^ (a * I) := by positivity
  have w100292 : card (C ⊕ Λ) ≤ 2 ^ J := by rw [Fintype.card_sum, w513829, pow_succ]; omega
  obtain ⟨cl, w005232⟩ := w353509 (A := Λ) (K := Fin J) (by rw [Fintype.card_fin, w513829, pow_succ]; omega)
  have w613879 : card X ≤ card w236689 * 2 ^ M := by
    cases w641148
    · refine Nat.le_of_mul_le_mul_right (c := γ) ?_ hγ
      linarith [Nat.mul_le_mul_right (card X) hG, Nat.mul_le_mul_right (2 ^ M * γ) hcap,
        Nat.zero_le (a * I * n₀), Nat.zero_le (γ * card w435135)]
    · linarith [Nat.mul_le_mul_left (a * n₀) (Nat.one_le_two_pow (n := a * I)),
        Nat.mul_le_mul_right (2 ^ M) hcap]
  have hpk : ∀ κ, w641148 = true ∨ w767388 σ₁ w501155 κ → w733118.w911346 γ (st · · κ) (op · · κ) w236689 J M := by
    refine fun κ hκ => w733118.w537074 hγ h1 w100292 ?_
    cases w641148
    · obtain ⟨g1, g2⟩ := hgd κ (by simpa using hκ)
      have := w461000 (st := (st · · κ)) (op := (op · · κ)) hG hX (w660186 κ) g1 (by convert g2)
      linarith [Nat.mul_le_mul_right (2 ^ M * γ) hcap]
    · have := w733118.w269669 (st := (st · · κ)) (op := (op · · κ)) hγ (Z := 2 ^ (a * I)) w512847
        (by rw [Fintype.card_sum]; omega)
      linarith [Nat.mul_le_mul_right (5 * 2 ^ (a * I) * γ) w093696, Nat.mul_le_mul_right γ h3,
        Nat.mul_le_mul_right (2 ^ M * γ) hcap, Nat.zero_le (a * n₀ * 2 ^ (a * I) * γ)]
  refine ⟨fun κ => w733118.w223229 e cd γ (st · · κ) (op · · κ) cl,
    fun κ => w733118.w464543 γ (st · · κ) (op · · κ), ?_, fun κ hg => ?_,
    fun κ hκ => w548067 e hc h0 hγ (hpk κ hκ) w005232 (w878216 · · κ) (w660186 κ) (w111155 κ) (hV κ)⟩
  · rw [mul_assoc 4] at hq hq₀
    rw [mul_add] at hq
    have w911673 : card (w508236 w091031 l (a' + 1) J) + card (w268332 ⊕ w534253 ⊕ Unit) ≤ q := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]; omega
    exact w733118.w856266 (q := q) e cd hst w825371 w513829 hΛ hC cl (w021091 hL hw) hγ h1 hN
      (w613879.trans hN) (by omega) w911673 (by omega) (by omega) hσ (by omega)
  · refine le_trans (Nat.mul_le_mul_left _ ?_) (hgd κ hg).2
    convert w733118.w831429 (st := (st · · κ)) (op := (op · · κ)) (hpk κ (.inr hg))
        (Sum.inr (α := w435135))

end
end w357961.v810778
