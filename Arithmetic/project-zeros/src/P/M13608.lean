module
public import P.M63457
import P.M84179

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.v509967

namespace w830890
variable {𝓛 : w412838} {w435135 w253276 w534253 ι : Type} [Fintype w253276] [Fintype w534253]

lemma w245712 {w236689 w046264 w812906 : Type} [Fintype w236689] {l : ℕ} {E : (w046264 ⊕ w812906 × v188849 l → F) → w654877} {w222901 : w236689 → w046264 → F}
    {tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool)} {v : (w435135 → w689164 l) → w654877} (h : w305226 E w222901 tg v) (τ : Equiv.Perm w236689) :
    w305226 E (fun j => w222901 (τ j)) (fun j => tg (τ j)) v := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu : ∀ P : w236689 × w812906 → Prop, (∃! s : w236689 × w812906, P (τ s.1, s.2)) ↔ ∃! s, P s := fun P =>
    Equiv.existsUnique_congr (τ.prodCongr (Equiv.refl w812906)) fun _ => Iff.rfl
  have hn : ∀ t, (∀ j s, tg (τ j) s ≠ some t) ↔ ∀ j s, tg j s ≠ some t := fun t =>
    (τ.surjective.forall (p := fun j => ∀ s, tg j s ≠ some t)).symm
  refine ⟨fun o => (hu _).2 (h1 o), fun t => ?_, fun x => ?_⟩
  · rcases h2 t with h | h
    · exact .inl fun b => (hu _).2 (h b)
    · exact .inr fun b => (hn _).2 (h b)
  · rw [h3 x]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hn]
    congr 1
    exact (Equiv.prod_comp τ _).symm

variable {ν : w435135 ≃ w231743 𝓛} {w364621 : Option w253276 ↪ (Option w534253 → F)} {w161820 : (ι → F) → Prop}
  {w222901 : (ι → F) → 𝓛.w236689 → 𝓛.w046264 → F} {tg : (ι → F) → 𝓛.w236689 → 𝓛.w812906 → Option (w435135 ⊕ w253276 × Bool)}
  {E : (𝓛.w102026 → F) → w654877} {v : (ι → F) → (w435135 → w689164 (𝓛.l + 1)) → w654877} {s N q σ : ℕ}

lemma w718706 (hF : w523590 s fun x => w174955 (w752842 ν) w364621 (w222901 x) (tg x)) (h1 : w748890 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ)
    (h3 : card w534253 + σ + 2 * 𝓛.T + 10 ^ 5 ≤ q) : ∃ τ : (ι → F) → Equiv.Perm 𝓛.w236689,
    w523590 (s + N * q ^ 50) (fun x => w174955 (w752842 ν) w364621 (fun j => w222901 x (τ x j)) fun j => tg x (τ x j)) ∧
    ∀ x c, (𝓛.H + 1) * ∑ a : v188849 𝓛.T × 𝓛.w464435, wt (fun s => w219813 ν ((tg x (τ x (a.1, c, a.2)) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => w219813 ν ((tg x (τ x p) s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.w812906 := by
  have w055263 : 10 ^ 5 ≤ q := by omega
  have w117710 : σ ≤ q := by omega
  have hR : card 𝓛.w236689 * card (𝓛.w046264 ⊕ 𝓛.w812906 × ((Bool ⊕ 𝓛.w613442) ⊕ Option w534253 ⊕ Unit)) ≤ N * q := h1.w889972 (by omega)
  let ac : 𝓛.w812906 ↪ 𝓛.w046264 ⊕ 𝓛.w812906 × ((Bool ⊕ 𝓛.w613442) ⊕ Option w534253 ⊕ Unit) :=
    ⟨fun s => .inr (s, .inl (.inl false)), fun a b h => by simpa using h⟩
  let w169351 : (v188849 𝓛.T × 𝓛.w464435) × Fin (𝓛.H + 1) ≃ 𝓛.w236689 :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))
  obtain ⟨σ', hb, hn⟩ := w523590.w331937 (q := q ^ 2) w169351 ac hR h2 (by nlinarith)
  refine ⟨fun x => σ' (w174955 (w752842 ν) w364621 (w222901 x) (tg x)), (hF.comp hn).le ?_ fun x => rfl, fun x c => ?_⟩
  · rw [Fintype.card_prod]
    have e : N * q * (q ^ 2) ^ 20 = N * q ^ 41 := by ring
    have w965468 : q ^ 1 ≤ q ^ 41 := pow_le_pow_right₀ (by omega) (by norm_num)
    have w268965 : q ^ 1 ≤ q ^ 9 := pow_le_pow_right₀ (by omega) (by norm_num)
    rw [pow_one] at w965468 w268965
    have a1 : N * q ≤ N * q ^ 41 := Nat.mul_le_mul_left _ w965468
    have a2 : N * q ^ 41 * 2 ≤ N * q ^ 50 :=
      calc N * q ^ 41 * 2 ≤ N * q ^ 41 * q ^ 9 := Nat.mul_le_mul_left _ (by omega)
        _ = N * q ^ 50 := by ring
    omega
  · have := hb (w174955 (w752842 ν) w364621 (w222901 x) (tg x)) c
    rw [Fintype.card_fin] at this
    rw [Equiv.sum_comp (σ' (w174955 (w752842 ν) w364621 (w222901 x) (tg x)))
      (fun p => wt fun s => w219813 ν ((tg x p s).bind Sum.getLeft?))]
    exact this

theorem w195058 (c0 : w364621 none = 0) (c1 : ∀ t, w364621 (some t) none = 1)
    (hF : w523590 s fun x => w174955 (w752842 ν) w364621 (w222901 x) (tg x)) (hw : ∀ x, w161820 x → w305226 E (w222901 x) (tg x) (v x))
    (hc : ∀ x, w161820 x → #{p : 𝓛.w236689 × 𝓛.w812906 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.w816339 * 2 ^ 𝓛.T)
    (h1 : w748890 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ) (h3 : card w534253 + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q)
    (h4 : card 𝓛.w812906 ≤ 2 ^ 𝓛.T) : ∃ w758493 : (ι → F) → w308973 𝓛,
    (∀ x, w161820 x → (w758493 x).v364617 ∧ ∀ w, (w758493 x).val E w = v x fun o => w (ν o)) ∧
    w597079 w161820 (s + N * q ^ 50 + N * q ^ 100) fun x (y : v188849 𝓛.T × Option _) => y.2.elim 1 ((w758493 x).v970709 y.1) := by
  obtain ⟨τ, w074585, w766263⟩ := w718706 hF h1 h2 (by omega)
  have hw' : ∀ x, w161820 x → w305226 E (fun j => w222901 x (τ x j)) (fun j => tg x (τ x j)) (v x) :=
    fun x hx => w245712 (hw x hx) (τ x)
  have hc' : ∀ x, w161820 x → #{p : 𝓛.w236689 × 𝓛.w812906 | ∃ t, tg x (τ x p.1) p.2 = some (.inr t)} ≤ 𝓛.w816339 * 2 ^ 𝓛.T :=
    fun x hx => (Finset.card_equiv ((τ x).prodCongr (Equiv.refl _)) (by simp)).trans_le (hc x hx)
  have h2' : 3 * N ≤ 2 ^ σ := by nlinarith
  refine ⟨fun x => w838232 ν (w573907 fun j => tg x (τ x j)) (fun j => w222901 x (τ x j)) fun j => tg x (τ x j),
    fun x hx => ?_, control hw' c0 c1 w074585 hc' h1 h2' h3⟩
  have ho := w476964 (hw' x hx) (hc' x hx)
  exact ⟨w435554 ho (hw' x hx) h4 (w766263 x), w679380 ho (hw' x hx)⟩

def w236314 (𝓛 : w412838) : 𝓛.v921748 × v188849 𝓛.T' ≃ w231743 𝓛 where
  toFun o := (𝓛.ε (o.2, o.1.1), o.1.2)
  invFun w := (((𝓛.ε.symm w.1).2, w.2), (𝓛.ε.symm w.1).1)
  left_inv o := by simp
  right_inv w := by simp

def w395860 (𝓛 : w412838) : (v188849 𝓛.T → 𝓛.v921748 → F) ≃ (Unit → 𝓛.v921748 × v188849 𝓛.T' → w689164 (𝓛.l + 1)) where
  toFun y _ o := 𝓛.w343252 y (w236314 𝓛 o)
  invFun w g q := w () (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2
  left_inv y := by funext g q; simp [w412838.w343252, w236314]
  right_inv w := by funext _ o j; simp [w412838.w343252, w236314]

lemma w567381 {P : w110169} {k : ℕ} {R : Type} [Fintype R] {w501155 : R → Option (ℕ × Bool)}
    {f : (v188849 𝓛.T → 𝓛.v921748 → F) → w654877} {V : (R → F) → (𝓛.v921748 × v188849 𝓛.T' → w689164 (𝓛.l + 1)) → w654877}
    (h : v162585 P k (fun w : 𝓛.v921748 × v188849 𝓛.T' → w689164 (𝓛.l + 1) =>
      f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) w501155 V) (hQ : 1 ≤ P.Q) (e : R ↪ v188849 𝓛.T × Fin 𝓛.k₀)
    (L : (v188849 𝓛.T → 𝓛.v921748 → F) → w654877) (h1 : ∀ y, w988864 0 P.i₀ (L y)) (h2 : ∑ y, w225675 P.w196953.D (L y) ≤ 2 ^ P.c) :
    w217070 (2 * k / 2 ^ P.w196953.s) (w403448 P.w196953.H P.i₀ (∑ y, L y * f y)) (w403448 P.w196953.H (P.i₀ + k) (∑ y, L y *
      ∑ κ : v188849 𝓛.T × Fin 𝓛.k₀ → F, v777704 ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ v900361.w767388 P.σ w501155 fun r => κ (e r)) *
        V (fun r => κ (e r)) fun o => 𝓛.w343252 y (w236314 𝓛 o))) := by
  set W := w395860 𝓛
  have H := h.2 Unit (by simpa using hQ) (fun x => L (W.symm x)) (fun x => h1 _)
    (by rw [W.symm.sum_comp (fun y => w225675 P.w196953.D (L y))]; exact h2)
  have e1 : ∑ y, L y * f y = ∑ x : Unit → 𝓛.v921748 × v188849 𝓛.T' → w689164 (𝓛.l + 1), L (W.symm x) *
      ∏ q, f (fun g q' => x q (q', (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) := by
    rw [← W.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    rw [W.symm_apply_apply, Fintype.prod_unique]
    exact congrArg (L y * f ·) (W.symm_apply_apply y).symm
  have e2 : ∀ y, (∑ κ : v188849 𝓛.T × Fin 𝓛.k₀ → F, v777704 ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧
      v900361.w767388 P.σ w501155 fun r => κ (e r)) * V (fun r => κ (e r)) fun o => 𝓛.w343252 y (w236314 𝓛 o)) =
      ∑ κ : Unit → R → F, v777704 (∀ j, ∑ q, w361913 w501155 (κ q) j ≤ P.σ) * ∏ q, V (κ q) (W y q) := by
    intro y
    rw [← (Equiv.funUnique Unit (R → F)).symm.sum_comp]
    simp only [← w123454, mul_assoc]
    rw [w605539 (0 : F) e e.injective (fun κ => v777704 (v900361.w767388 P.σ w501155 κ) * V κ fun o => 𝓛.w343252 y (w236314 𝓛 o))]
    refine sum_congr rfl fun κ _ => ?_
    simp [v900361.w767388]
    exact .inl rfl
  have w694113 : (∑ y, L y * ∑ κ : v188849 𝓛.T × Fin 𝓛.k₀ → F, v777704 ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧
      v900361.w767388 P.σ w501155 fun r => κ (e r)) * V (fun r => κ (e r)) fun o => 𝓛.w343252 y (w236314 𝓛 o)) =
      ∑ x, L (W.symm x) * ∑ κ : Unit → R → F, v777704 (∀ j, ∑ q, w361913 w501155 (κ q) j ≤ P.σ) * ∏ q, V (κ q) (x q) := by
    rw [← W.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    rw [W.symm_apply_apply, e2]
  rw [e1, w694113]
  exact H

lemma v542752 {k u A : ℕ} (hA : 𝓛.k₀ + k + 𝓛.w816339 + 𝓛.w342685 +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.w464435 * (u + card 𝓛.w046264 + card 𝓛.w812906) + 1) = A) :
    𝓛.k₀ + k + 1 ≤ A ∧ w748890 𝓛 (A * 2 ^ 𝓛.T) ∧ card 𝓛.w236689 * u ≤ A * 2 ^ 𝓛.T := by
  have hW : card 𝓛.w236689 = 2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.w464435) := by simp [w412838.w236689, Fintype.card_prod]
  subst hA
  refine ⟨?_, ?_, ?_⟩
  · have : 1 ≤ (𝓛.H + 1) * (𝓛.π + card 𝓛.w464435 * (u + card 𝓛.w046264 + card 𝓛.w812906) + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  · unfold w748890
    rw [hW]
    have e : (𝓛.k₀ + k + 𝓛.w816339 + 𝓛.w342685 + (𝓛.H + 1) * (𝓛.π + card 𝓛.w464435 * (u + card 𝓛.w046264 + card 𝓛.w812906) + 1)) * 2 ^ 𝓛.T =
        2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.w464435) * (card 𝓛.w046264 + card 𝓛.w812906) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.w816339 + 𝓛.w342685 + 1) +
          2 ^ 𝓛.T * (𝓛.k₀ + k + (𝓛.H + 1) * card 𝓛.w464435 * u + 𝓛.H) := by ring
    omega
  · rw [hW]
    have e : (𝓛.k₀ + k + 𝓛.w816339 + 𝓛.w342685 + (𝓛.H + 1) * (𝓛.π + card 𝓛.w464435 * (u + card 𝓛.w046264 + card 𝓛.w812906) + 1)) * 2 ^ 𝓛.T =
        2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.w464435) * u + 2 ^ 𝓛.T * (𝓛.k₀ + k + 𝓛.w816339 + 𝓛.w342685 +
          (𝓛.H + 1) * (𝓛.π + card 𝓛.w464435 * (card 𝓛.w046264 + card 𝓛.w812906) + 1)) := by ring
    omega

lemma w280063 {A T q k₀ k : ℕ} (hA : k₀ + k + 1 ≤ A) (hq : 1 ≤ q) (h : A * q ^ 1030 ≤ 2 ^ T) :
    2 * (A * 2 ^ T * q) ≤ 2 ^ (2 * T + 1) ∧ A * 2 ^ T ≤ 2 ^ (2 * T) ∧ q ≤ 2 ^ (2 * T + 1) ∧
      k₀ * 2 ^ T + k + 1 ≤ A * 2 ^ T := by
  have hA1 : 1 ≤ A := by omega
  have w094685 : 0 < q ^ 1030 := by positivity
  have w985840 : q ^ 1 ≤ q ^ 1030 := pow_le_pow_right₀ hq (by norm_num)
  rw [pow_one] at w985840
  have w074880 : A * q ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ w985840) h
  have hA2 : A ≤ 2 ^ T := le_trans (Nat.le_mul_of_pos_right _ (by omega)) w074880
  have w423175 : q ≤ 2 ^ T := le_trans (Nat.le_mul_of_pos_left _ (by omega)) w074880
  have hT : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have e1 : 2 ^ (2 * T + 1) = 2 * (2 ^ T * 2 ^ T) := by ring
  have e2 : 2 ^ (2 * T) = 2 ^ T * 2 ^ T := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, mul_comm A, mul_assoc]; gcongr
  · rw [e2]; gcongr
  · rw [e1]; nlinarith
  · nlinarith

lemma w554792 {N q a b : ℕ} (hN : 1 ≤ N) (hq : 1000 ≤ q) (ha : a ≤ 150 * (N * q)) (hb : b ≤ 5 * (N * q)) :
    1 + (a + (10 * (N * q ^ 1020 + N * q ^ 50 + N * q ^ 100) + 10 * b)) ≤ N * q ^ 1030 := by
  have w094685 : 1 ≤ q := by omega
  have p1 : q ^ 1 ≤ q ^ 1020 := pow_le_pow_right₀ w094685 (by norm_num)
  rw [pow_one] at p1
  have w325117 : q ^ 50 ≤ q ^ 1020 := pow_le_pow_right₀ w094685 (by norm_num)
  have w385563 : q ^ 100 ≤ q ^ 1020 := pow_le_pow_right₀ w094685 (by norm_num)
  have w104144 : q ^ 1 ≤ q ^ 10 := pow_le_pow_right₀ w094685 (by norm_num)
  rw [pow_one] at w104144
  have w109661 : 1000 ≤ q ^ 10 := le_trans hq w104144
  have e : N * q ^ 1030 = N * q ^ 1020 * q ^ 10 := by ring
  have m1 : N * q ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ p1
  have w373009 : N * q ^ 50 ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ w325117
  have w183363 : N * q ^ 100 ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ w385563
  have m0 : 1 ≤ N * q ^ 1020 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have w745251 : N * q ^ 1020 * 1000 ≤ N * q ^ 1020 * q ^ 10 := Nat.mul_le_mul_left _ w109661
  omega

end w830890
end
end w357961.v810778
