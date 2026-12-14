module

public import P.M57633

@[expose] public section

namespace w357961.v810778.w877358
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967

variable {J J' O : Type} [Fintype J] {n b B q T : ℕ}

def w135607 (B : ℕ) (c : O → Option (Fin b) → F) : Prop := ∀ o, c o none = 1 → w733006 (fun t => c o (some t)) < B

lemma w135607.w319538 {G P : Type} [Fintype O] {c : O → Option (Fin b) → F} (h : w135607 B c) {Ψ : O → Option (G × (J ⊕ P))}
    (hΨ : w356089 Ψ) : w135607 B (w319538 Ψ c) := fun p e => by
  obtain ⟨o, ho⟩ := w564150 e
  rw [w248751 hΨ c ho] at e ⊢
  exact h o e

lemma w099390 (σ : J ≃ J) (p : J → Prop) : v990159 (fun s => p (σ s)) = v990159 p :=
  card_bij (fun s _ => σ s) (by simp) (by simp) fun s hs => ⟨σ.symm s, by simpa using hs, by simp⟩

lemma w859741 {G : Type} [Fintype G] (p : G × J → Prop) : ∑ g, v990159 (fun a => p (g, a)) = v990159 p := by
  simp only [v990159, card_filter, Fintype.sum_prod_type]

def w705562 {π : ℕ} (b : ℕ) (s : Fin B × Fin π) : Option (Fin b) → F := v089970 (w687516 b s.1)

lemma w130608 {π : ℕ} {γ : Fin b → F} (h : w733006 γ < B) :
    π ≤ v990159 fun s : Fin B × Fin π => w705562 b s = v089970 γ := by
  rw [← w894181]
  refine (card_fin π).ge.trans (card_le_card_of_injOn (fun p => (⟨_, h⟩, p)) (fun p _ => ?_) fun _ _ _ _ e => by
    simpa using e)
  exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, congrArg v089970 (w348184 rfl).symm⟩)

lemma w808528 {γ γ' : Fin b → F} (h : v089970 γ = v089970 γ') : γ = γ' := funext (w551054.1 h).2

section
variable {w767388 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}
  {σ : (J → Option (Fin b) → F) → J ≃ J} {e : J ≃ Fin n}

def v189190 (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J'))
    (σ : (J → Option (Fin b) → F) → J ≃ J) (d : J ⊕ J' → v188849 T) (c : v188849 T × J → Option (Fin b) → F) :
    v188849 T × J → Option (v188849 T × (J ⊕ J')) :=
  w672876 d fun g => φ (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)

lemma w166482 {k : v188849 T → J → Option (Fin b) → F} {c : v188849 T × J → Option (Fin b) → F}
    {φ : v188849 T → J → Option (J ⊕ J')} (h : ∀ g, w492574 (k g) (fun a => c (g, a)) (φ g)) (d : J ⊕ J' → v188849 T)
    (o : v188849 T × J) (e : c o none = 1) : w672876 d φ o ≠ none := by
  simpa [w672876] using (h o.1).total o.2 e

lemma w067300 (h1 : ∀ k c, v762379 B q k c → w767388 k c) (h2 : ∀ k c, w767388 k c → w492574 k c (φ k c))
    (hσ : ∀ c : J → Option (Fin b) → F, w328781 e fun s => c (σ c s)) {m : ℕ} (hm : 0 < m) (ι : ℕ → v188849 T)
    {c : v188849 T × J → Option (Fin b) → F} (hc : w135607 B c) :
    (∀ g, w767388 (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)) ∧ w356089 (v189190 φ σ (shift e m ι) c) ∧
    (∀ o, c o none = 1 → v189190 φ σ (shift e m ι) c o ≠ none) ∧
    ∀ γ g, m * v990159 (fun s => w319538 (v189190 φ σ (shift e m ι) c) c (g, s) = v089970 γ) ≤
      ∑ j ∈ range m, v990159 (fun a => c (g - ι j, a) = v089970 γ) + m * m := by
  have g1 : ∀ g, w767388 (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a) := fun g =>
    h1 _ _ ⟨fun a => hc (g, a), fun γ _ => by rw [w099390 _ fun a => c (g, a) = v089970 γ]; exact Nat.le_add_right ..⟩
  have g2 := fun g => h2 _ _ (g1 g)
  refine ⟨g1, w356089.w672876 fun g => (g2 g).inj, w166482 g2 _, fun γ g => ?_⟩
  exact (w797732 e hm ι c _ _ g2 (fun g => hσ fun a => c (g, a)) γ g).trans_eq
    (congrArg (· + m * m) (sum_congr rfl fun j _ => w099390 _ fun a => c (g - ι j, a) = v089970 γ))
end

abbrev v426013 (J J' : Type) := ((J ⊕ J') ⊕ J') ⊕ J'

theorem v395425 {c₁ : ℕ} (hM : w390633 c₁) : ∃ c, ∀ (T B π q b : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T →
    ∃ (J' : Type) (_ : Fintype J') (w767388 : (v188849 T × Fin B × Fin π → Option (Fin b) → F) → Prop)
      (Ψ : (v188849 T × Fin B × Fin π → Option (Fin b) → F) → v188849 T × Fin B × Fin π →
        Option (v188849 T × v426013 (Fin B × Fin π) J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * (B * π) ∧
      (∀ k : v188849 T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | w733006 (k o) = γ} ≤ (π + 1) * 2 ^ T) →
        (∀ o, w733006 (k o) < B) → w767388 (fun o => v089970 (k o)) ∧ w356089 (Ψ fun o => v089970 (k o)) ∧
          (∀ o, Ψ (fun o => v089970 (k o)) o ≠ none) ∧
          ∀ o g s, Ψ (fun o => v089970 (k o)) o = some (g, .inl (.inl (.inl s))) → w733006 (k o) = s.1) ∧
      w366161 (Fin ((T + 1) ^ 4)) (c * q ^ 2 * (B * π) * (T + 1) ^ 4) w767388 Ψ := by
  obtain ⟨c, hS⟩ := w767405 hM
  refine ⟨9 * c + 10 ^ 6, fun T B π q b hq hB hb hT h1 h2 => ?_⟩
  have w513829 : card (Fin B × Fin π) = B * π := by simp
  have hq' : q * 2 ^ (T / 2 + 3) ≤ B * π := le_trans (by gcongr; exact Nat.le_mul_of_pos_right _ hB) h1
  have w768266 : q ≤ B * π := (Nat.le_mul_of_pos_right _ (by positivity)).trans hq'
  obtain ⟨n, hn⟩ : ∃ n, B * π = n + 1 := ⟨B * π - 1, by omega⟩
  have w247127 : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by simp) _
  obtain ⟨J', _, w767388, φ, s1, -, w624511, w886459, w407511⟩ := hS (Fin B × Fin π) (Fin ((T + 1) ^ 4)) b B q T (3 * (T + 1) ^ 4) hq hB
    (w513829 ▸ w768266) (w513829 ▸ h2) (by simp; omega)
  let e : Fin B × Fin π ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (w513829.trans hn)
  have : Nonempty (Fin B × Fin π) := ⟨e.symm 0⟩
  obtain ⟨σ, hσ, w186996⟩ := w178139 (C := Option (Fin b)) e (hn ▸ h2) (by simpa)
  obtain ⟨ι₁, ι₂, hι⟩ := w394379 (show T / 2 + (T - T / 2) = T by omega)
  have w917848 := ((w407511.sorted w186996).w672876 (shift e (2 ^ (T / 2)) ι₁)).v387518
    (((w407511.sorted w186996).w672876 (shift e (2 ^ (T - T / 2)) ι₂)).v387518 ((w407511.v144756 (w705562 b)).w672876 0))
  refine ⟨J', inferInstance, _, _, s1.trans (by rw [w513829]; gcongr; omega), fun k w456038 w475049 => ?_, w917848.mono ?_⟩
  swap
  · simp only [w513829, Fintype.card_option, Fintype.card_fin, ← hn]
    have a1 : (T + 1) ^ 3 ≤ (T + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have a2 : 1 ≤ q ^ 2 := by apply Nat.one_le_pow; exact hq
    have a3 : B * π * (b + 1) ≤ B * π * (T + 1) ^ 4 := by gcongr; omega
    have w560602 := Nat.mul_le_mul_left (B * π) a1
    have w531508 := Nat.mul_le_mul_right (B * π * (T + 1) ^ 4) a2
    generalize (T + 1) ^ 4 = w, (T + 1) ^ 3 = w', B * π = N, q ^ 2 = Q at a3 w560602 w531508 ⊢
    nlinarith
  have w702372 : w135607 B fun o => v089970 (k o) := fun o _ => w475049 o
  obtain ⟨g1, w674330, t1, n1⟩ := w067300 w624511 w886459 hσ (Nat.two_pow_pos (T / 2)) ι₁ w702372
  have l1 := w702372.w319538 w674330
  obtain ⟨g2, w399631, t2, w570428⟩ := w067300 w624511 w886459 hσ (Nat.two_pow_pos (T - T / 2)) ι₂ l1
  have w079641 := l1.w319538 w399631
  set Ψ₁ := v189190 φ σ (shift e (2 ^ (T / 2)) ι₁) fun o => v089970 (k o)
  set x₁ := w319538 Ψ₁ fun o => v089970 (k o)
  set Ψ₂ := v189190 φ σ (shift e (2 ^ (T - T / 2)) ι₂) x₁
  set x₂ := w319538 Ψ₂ x₁
  have w731638 : ∀ g, w767388 (w705562 b) fun a => x₂ (g, a) := fun g => w624511 _ _ ⟨fun a => w079641 (g, a), fun γ hγ => by
    have e0 : ∑ g, v990159 (fun a => v089970 (k (g, a)) = v089970 γ) ≤ (π + 1) * (2 ^ (T / 2) * 2 ^ (T - T / 2)) := by
      rw [w859741 fun o => v089970 (k o) = v089970 γ, ← pow_add, show T / 2 + (T - T / 2) = T by omega, ← w894181]
      exact (card_le_card fun o ho => by simpa using congrArg w733006 (w808528 (mem_filter.1 ho).2)).trans (w456038 ⟨_, hγ⟩)
    have e1 := w248465 (Nat.two_pow_pos _) (Nat.two_pow_pos _) ι₁ ι₂ hι _ _ _ e0 (n1 γ) (w570428 γ) g
    have e2 := w130608 (π := π) hγ
    have w694113 : 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have w033666 : 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 3) := by
      have := Nat.two_pow_pos (T / 2); simp only [pow_succ] at w694113 ⊢; omega
    rw [w513829]
    exact (Nat.mul_le_mul_left q (e1.trans (by omega))).trans ((mul_add q _ _).le.trans (Nat.add_le_add_left hq' _))⟩
  have w894543 := fun g => w886459 _ _ (w731638 g)
  refine ⟨⟨g1, g2, w731638⟩, w674330.v387518 (w399631.v387518 (w356089.w672876 fun g => (w894543 g).inj)), fun o => w491116 (t1 o rfl) fun p hp => ?_,
    fun o g s h => ?_⟩
  · have a1 : x₁ p none = 1 := congrFun (w248751 w674330 _ hp) none
    exact w491116 (t2 p a1) fun p' hp' => w166482 w894543 _ _ ((congrFun (w248751 w399631 _ hp') none).trans a1)
  · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 (w873179.1 h)
    obtain ⟨p', hp', h⟩ := Option.bind_eq_some_iff.1 (w873179.1 h)
    have := ((w248751 w399631 x₁ hp').trans (w248751 w674330 _ hp)).symm.trans ((w894543 p'.1).key _ _ (w155664.1 h).1).1
    rw [w808528 this, w042790 (s.1.2.trans_le hb)]

end
end w357961.v810778.w877358
