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
  have u : ∀ z, (∃! s : w236689 × w812906, tg s.1 s.2 = z) → ∃! s : w236689 × w812906, tg (τ s.1) s.2 = z := fun z =>
    ((τ.prodCongr (Equiv.refl w812906)).existsUnique_congr fun _ => Iff.rfl).2
  have n : ∀ t, (∀ b j s, tg (τ j) s ≠ some (.inr (t, b))) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := fun t =>
    forall_congr' fun b => (τ.surjective.forall (p := fun j => ∀ s, tg j s ≠ some (.inr (t, b)))).symm
  refine ⟨fun o => u _ (h.1 o), fun t => (h.2.1 t).imp (fun a b => u _ (a b)) (n t).2, fun x => ?_⟩
  rw [h.2.2]
  refine sum_congr rfl fun y _ => ?_
  simp only [n]
  exact congrArg _ (Equiv.prod_comp τ fun j => E (Sum.elim (w222901 j) fun p =>
    (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)).symm

lemma w118107 {w236689 w812906 : Type} [Fintype w236689] [Fintype w812906] (tg : w236689 → w812906 → Option (w435135 ⊕ w253276 × Bool))
    (τ : Equiv.Perm w236689) : #{s : w236689 × w812906 | ∃ t, tg (τ s.1) s.2 = some (.inr t)} =
      #{s : w236689 × w812906 | ∃ t, tg s.1 s.2 = some (.inr t)} :=
  card_equiv (τ.prodCongr (Equiv.refl w812906)) fun s => by simp

variable {ν : w435135 ≃ w231743 𝓛} {w364621 : Option w253276 ↪ (Option w534253 → F)} {w161820 : (ι → F) → Prop}
  {w222901 : (ι → F) → 𝓛.w236689 → 𝓛.w046264 → F} {tg : (ι → F) → 𝓛.w236689 → 𝓛.w812906 → Option (w435135 ⊕ w253276 × Bool)}
  {E : (𝓛.w102026 → F) → w654877} {v : (ι → F) → (w435135 → w689164 (𝓛.l + 1)) → w654877} {s N q σ : ℕ}

lemma w718706 (hF : w523590 s fun x => w174955 (w752842 ν) w364621 (w222901 x) (tg x)) (h1 : w748890 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ)
    (h3 : card w534253 + σ + 2 * 𝓛.T + 10 ^ 5 ≤ q) : ∃ τ : (ι → F) → Equiv.Perm 𝓛.w236689,
    w523590 (s + N * q ^ 50) (fun x => w174955 (w752842 ν) w364621 (fun j => w222901 x (τ x j)) fun j => tg x (τ x j)) ∧
    ∀ x c, (𝓛.H + 1) * ∑ a : v188849 𝓛.T × 𝓛.w464435, wt (fun s => w219813 ν ((tg x (τ x (a.1, c, a.2)) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => w219813 ν ((tg x (τ x p) s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.w812906 := by
  have hr := h1.w889972 (w534253 := w534253) (q := q) (by omega)
  obtain ⟨τ, t1, t2⟩ := w523590.w331937 (q := q ^ 2)
    ((Equiv.prodAssoc (v188849 𝓛.T) 𝓛.w464435 (Fin (𝓛.H + 1))).trans ((Equiv.refl _).prodCongr (.prodComm ..)))
    (w007812 := 𝓛.w046264 ⊕ 𝓛.w812906 × ((Bool ⊕ 𝓛.w613442) ⊕ Option w534253 ⊕ Unit))
    ⟨fun s => .inr (s, .inl (.inl false)), fun _ _ h => by simpa using h⟩ hr h2 (by nlinarith)
  refine ⟨fun x => τ (w174955 (w752842 ν) w364621 (w222901 x) (tg x)), (hF.comp t2).le ?_ fun x => rfl, fun x c => ?_⟩
  · have : Fact (2 ≤ q) := ⟨by omega⟩
    have : N * q + N * q * (q ^ 2) ^ 20 ≤ N * q ^ 50 := by
      have : N * q ≤ N * q ^ 1 := by simp
      rw [← pow_mul]; nb
    rw [Fintype.card_prod]; omega
  · have := t1 (w174955 (w752842 ν) w364621 (w222901 x) (tg x)) c
    rw [Fintype.card_fin] at this
    rw [Equiv.sum_comp (τ _) fun p => wt fun s => w219813 ν ((tg x p s).bind Sum.getLeft?)]
    exact this

theorem w195058 (c0 : w364621 none = 0) (c1 : ∀ t, w364621 (some t) none = 1)
    (hF : w523590 s fun x => w174955 (w752842 ν) w364621 (w222901 x) (tg x)) (hw : ∀ x, w161820 x → w305226 E (w222901 x) (tg x) (v x))
    (hc : ∀ x, w161820 x → #{p : 𝓛.w236689 × 𝓛.w812906 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.w816339 * 2 ^ 𝓛.T)
    (h1 : w748890 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ) (h3 : card w534253 + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q)
    (h4 : card 𝓛.w812906 ≤ 2 ^ 𝓛.T) : ∃ w758493 : (ι → F) → w308973 𝓛,
    (∀ x, w161820 x → (w758493 x).v364617 ∧ ∀ w, (w758493 x).val E w = v x fun o => w (ν o)) ∧
    w597079 w161820 (s + N * q ^ 50 + N * q ^ 100) fun x (y : v188849 𝓛.T × Option _) => y.2.elim 1 ((w758493 x).v970709 y.1) := by
  obtain ⟨τ, t1, t2⟩ := w718706 hF h1 h2 (by omega)
  have hw' := fun x hx => w245712 (hw x hx) (τ x)
  have hc' := fun x hx => (w118107 (tg x) (τ x)).trans_le (hc x hx)
  have ho := fun x hx => w476964 (hw' x hx) (hc' x hx)
  exact ⟨_, fun x hx => ⟨w435554 (ho x hx) (hw' x hx) h4 (t2 x), w679380 (ho x hx) (hw' x hx)⟩,
    control hw' c0 c1 t1 hc' h1 (le_trans (by nlinarith) h2) h3⟩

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
  have H := h.2 Unit (by simpa) (fun w => L ((w395860 𝓛).symm w)) (fun _ => h1 _)
    (by rwa [(w395860 𝓛).symm.sum_comp fun y => w225675 P.w196953.D (L y)])
  rw [← (w395860 𝓛).sum_comp, ← (w395860 𝓛).sum_comp] at H
  simp only [Equiv.symm_apply_apply, Fintype.prod_unique, Fintype.sum_unique] at H
  convert H using 4 with y _ y
  · exact congrArg f ((w395860 𝓛).left_inv y).symm
  simp only [← w123454, mul_assoc]
  rw [w605539 0 e e.injective fun κ => v777704 (v900361.w767388 P.σ w501155 κ) * V κ fun o => 𝓛.w343252 y (w236314 𝓛 o)]
  exact (Fintype.sum_equiv (Equiv.funUnique Unit _) _ _ fun _ => rfl).symm

lemma v542752 {k u A : ℕ} (hA : 𝓛.k₀ + k + 𝓛.w816339 + 𝓛.w342685 +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.w464435 * (u + card 𝓛.w046264 + card 𝓛.w812906) + 1) = A) :
    𝓛.k₀ + k + 1 ≤ A ∧ w748890 𝓛 (A * 2 ^ 𝓛.T) ∧ card 𝓛.w236689 * u ≤ A * 2 ^ 𝓛.T := by
  have w333408 : card 𝓛.w236689 = 2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.w464435) := by simp
  have e : A = 𝓛.k₀ + k + 𝓛.w816339 + 𝓛.w342685 + (𝓛.H + 1) * 𝓛.π + (𝓛.H + 1) * card 𝓛.w464435 * u +
      (𝓛.H + 1) * card 𝓛.w464435 * (card 𝓛.w046264 + card 𝓛.w812906) + (𝓛.H + 1) := by rw [← hA]; ring
  refine ⟨by omega, ?_, ?_⟩
  · rw [w748890, w333408, mul_assoc, ← mul_add, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [w333408, mul_assoc, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)

lemma w280063 {A T q k₀ k : ℕ} (hA : k₀ + k + 1 ≤ A) (hq : 1 ≤ q) (h : A * q ^ 1030 ≤ 2 ^ T) :
    2 * (A * 2 ^ T * q) ≤ 2 ^ (2 * T + 1) ∧ A * 2 ^ T ≤ 2 ^ (2 * T) ∧ q ≤ 2 ^ (2 * T + 1) ∧
      k₀ * 2 ^ T + k + 1 ≤ A * 2 ^ T := by
  have w665042 : A * q ≤ 2 ^ T := (Nat.mul_le_mul_left A (Nat.le_self_pow (by omega) q)).trans h
  have hA2 : A ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ hq).trans w665042
  have w423175 : q ≤ 2 ^ T := (Nat.le_mul_of_pos_left _ (by omega)).trans w665042
  have e2 : 2 ^ (2 * T) = 2 ^ T * 2 ^ T := by rw [two_mul, pow_add]
  clear h
  refine ⟨?_, by rw [e2]; gcongr, w423175.trans (v638756 (by omega)), ?_⟩
  · rw [pow_succ, e2, mul_right_comm A, mul_comm 2]; gcongr
  · have h1 := Nat.mul_le_mul_right (2 ^ T) hA
    have h2 := Nat.le_mul_of_pos_right (k + 1) (Nat.two_pow_pos T)
    rw [add_assoc, add_mul] at h1
    omega

lemma w554792 {N q a b : ℕ} (hN : 1 ≤ N) (hq : 1000 ≤ q) (ha : a ≤ 150 * (N * q)) (hb : b ≤ 5 * (N * q)) :
    1 + (a + (10 * (N * q ^ 1020 + N * q ^ 50 + N * q ^ 100) + 10 * b)) ≤ N * q ^ 1030 := by
  have p : ∀ i j, i ≤ j → N * q ^ i ≤ N * q ^ j := fun i j h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have h0 := p 0 1020 (by omega)
  have h1 := p 1 1020 (by omega)
  have h2 := p 50 1020 (by omega)
  have h3 := p 100 1020 (by omega)
  have h4 := p (1020 + 1) 1030 (by omega)
  have h5 := Nat.mul_le_mul_left (N * q ^ 1020) hq
  rw [pow_succ, ← mul_assoc] at h4
  rw [pow_zero] at h0
  rw [pow_one] at h1
  omega

end w830890
end
end w357961.v810778
