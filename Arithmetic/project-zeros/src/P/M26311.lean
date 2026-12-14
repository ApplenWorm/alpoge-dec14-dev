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
    (hΨ : w356089 Ψ) : w135607 B (w319538 Ψ c) := by
  intro o ho
  obtain ⟨o', e⟩ := w564150 ho
  rw [w248751 hΨ c e] at ho ⊢
  exact h o' ho

lemma w099390 (σ : J ≃ J) (p : J → Prop) : v990159 (fun s => p (σ s)) = v990159 p := by
  unfold v990159
  exact Finset.card_equiv σ (by simp)

lemma w859741 {G : Type} [Fintype G] (p : G × J → Prop) : ∑ g, v990159 (fun a => p (g, a)) = v990159 p := by
  simp only [v990159, Finset.card_filter, Fintype.sum_prod_type]

def w705562 {π : ℕ} (b : ℕ) (s : Fin B × Fin π) : Option (Fin b) → F := v089970 (w687516 b s.1)

lemma w130608 {π : ℕ} {γ : Fin b → F} (h : w733006 γ < B) :
    π ≤ v990159 fun s : Fin B × Fin π => w705562 b s = v089970 γ := by
  have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin π)))
    (t := {s : Fin B × Fin π | w705562 b s = v089970 γ}) (fun p => ((⟨w733006 γ, h⟩ : Fin B), p))
    (by
      intro p _
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, congrArg v089970 (w348184 rfl).symm⟩) (by intro p _ p' _ e; simpa using e)
  simpa [v990159] using this

lemma w808528 {γ γ' : Fin b → F} (h : v089970 γ = v089970 γ') : γ = γ' := by
  funext t
  simpa [v089970] using congrFun h (some t)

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
  have hg : ∀ g, w767388 (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a) := fun g =>
    h1 _ _ ⟨fun a => hc (g, a), fun γ _ => by dsimp only; rw [w099390 (σ fun a => c (g, a)) (fun a => c (g, a) = v089970 γ)]; omega⟩
  have w495259 := fun g => h2 _ _ (hg g)
  refine ⟨hg, w356089.w672876 fun g => (w495259 g).inj, fun o => w166482 w495259 _ o, fun γ g => ?_⟩
  have := w797732 e hm ι c _ _ w495259 (fun g => hσ fun a => c (g, a)) γ g
  rwa [Finset.sum_congr rfl fun j _ => w099390 (σ fun a => c (g - ι j, a)) (fun a => c (g - ι j, a) = v089970 γ)] at this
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
  obtain ⟨c₀, hc₀⟩ := w767405 hM
  refine ⟨9 * c₀ + 10 ^ 6, fun T B π q b hq hB w287275 w108647 w022775 w651083 => ?_⟩
  have hp2 : 1 ≤ 2 ^ (T / 2 + 3) := Nat.one_le_two_pow
  have w768266 : q ≤ B * π := le_trans (by
    calc q = q * 1 * 1 := by ring
      _ ≤ q * B * 2 ^ (T / 2 + 3) := by gcongr; omega) w022775
  have w216720 : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  obtain ⟨J', _, w767388, φ, hJ', -, h1, h2, hst⟩ := hc₀ (Fin B × Fin π) (Fin ((T + 1) ^ 4)) b B q T (3 * (T + 1) ^ 4)
    hq hB (by simpa using w768266) (by simpa using w651083) (by simp; omega)
  obtain ⟨n, hn⟩ : ∃ n, B * π = n + 1 := Nat.exists_eq_add_one.mpr (by omega)
  have : Nonempty (Fin B × Fin π) := ⟨(⟨0, hB⟩, ⟨0, by rcases Nat.eq_zero_or_pos π with h | h <;> simp_all⟩)⟩
  let e : Fin B × Fin π ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by simpa using hn)
  obtain ⟨σ, hσ, w078566⟩ := w178139 (C := Option (Fin b)) e (T := T) (hn ▸ w651083) (by simpa using w108647)
  obtain ⟨ι₁, ι₂, hι⟩ := w394379 (T := T) (T₁ := T / 2) (T₂ := T - T / 2) (by omega)
  have hA := ((hst.sorted w078566).w672876 (shift e (2 ^ (T / 2)) ι₁ : _ ⊕ J' → v188849 T))
  have hB' := ((hst.sorted w078566).w672876 (shift e (2 ^ (T - T / 2)) ι₂ : _ ⊕ J' → v188849 T))
  have hC := (hst.v144756 (w705562 (π := π) b)).w672876 (0 : _ ⊕ J' → v188849 T)
  refine ⟨J', inferInstance, _, _,
    le_trans hJ' (by simp only [Fintype.card_prod, Fintype.card_fin]; gcongr; omega), ?_, (hA.v387518 (hB'.v387518 hC)).mono ?_⟩
  · intro k w810971 hk
    set c0 : v188849 T × (Fin B × Fin π) → Option (Fin b) → F := fun o => v089970 (k o) with hc0
    have w262360 : w135607 B c0 := fun o _ => hk o
    obtain ⟨g1, p1, t1, n1⟩ := w067300 h1 h2 hσ (m := 2 ^ (T / 2)) (by positivity) ι₁ w262360
    have w831488 := w262360.w319538 p1
    obtain ⟨g2, p2, t2, w570428⟩ := w067300 h1 h2 hσ (m := 2 ^ (T - T / 2)) (by positivity) ι₂ w831488
    have hL2 := w831488.w319538 p2
    set c1 := w319538 (v189190 φ σ (shift e (2 ^ (T / 2)) ι₁) c0) c0 with hc1
    set c2 := w319538 (v189190 φ σ (shift e (2 ^ (T - T / 2)) ι₂) c1) c1 with w009678
    have w376869 : 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 3) := by
      have a1 : 2 ^ (T - T / 2) ≤ 2 ^ (T / 2) * 2 :=
        (Nat.pow_le_pow_right (by norm_num) (show T - T / 2 ≤ T / 2 + 1 by omega)).trans_eq (pow_succ _ _)
      have a2 : 2 ^ (T / 2 + 3) = 2 ^ (T / 2) * 8 := by rw [pow_add]; norm_num
      have a3 := Nat.one_le_two_pow (n := T / 2)
      omega
    have w731638 : ∀ g, w767388 (w705562 b) fun a => c2 (g, a) := by
      intro g
      refine h1 _ _ ⟨fun a => hL2 (g, a), fun γ hγ => ?_⟩
      have hsum : ∑ g, v990159 (fun a => c0 (g, a) = v089970 γ) ≤ (π + 1) * (2 ^ (T / 2) * 2 ^ (T - T / 2)) := by
        rw [w859741 (fun o => c0 o = v089970 γ), ← pow_add, show T / 2 + (T - T / 2) = T by omega]
        refine le_trans (Finset.card_le_card ?_) (w810971 ⟨w733006 γ, hγ⟩)
        intro o
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => congrArg w733006 (w808528 h)
      have w004267 := w248465 (by positivity) (by positivity) ι₁ ι₂ hι (fun g => v990159 fun a => c0 (g, a) = v089970 γ)
        (fun g => v990159 fun a => c1 (g, a) = v089970 γ) (fun g => v990159 fun a => c2 (g, a) = v089970 γ) hsum (fun g => n1 γ g)
        (fun g => w570428 γ g) g
      have hP := w130608 (π := π) hγ
      simp only [Fintype.card_prod, Fintype.card_fin]
      have w456038 := Nat.mul_le_mul_left q w004267
      have w475049 := Nat.mul_le_mul_left q hP
      have w303567 := Nat.mul_le_mul_left q w376869
      have w824431 : q * 2 ^ (T / 2 + 3) ≤ q * B * 2 ^ (T / 2 + 3) := by
        rw [mul_comm q B, mul_assoc]; exact Nat.le_mul_of_pos_left _ hB
      exact (w456038.trans_eq (by ring : q * (π + 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2)) =
        q * π + q * (1 + 2 ^ (T    / 2) + 2 ^ (T - T / 2)))).trans (add_le_add w475049 ((w303567.trans w824431).trans w022775))
    have hM3 := fun g => h2 _ _ (w731638 g)
    refine ⟨⟨g1, g2, w731638⟩, w356089.v387518 p1 (w356089.v387518 p2 (w356089.w672876 fun g => (hM3 g).inj)), fun o => ?_, fun o g s h => ?_⟩
    · refine w491116 (t1 o rfl) fun p hp => w491116 (t2 p ?_) fun p' hp' => w166482 hM3 0 p' ?_
      · rw [hc1, w248751 p1 c0 hp]; rfl
      · rw [w009678, w248751 p2 c1 hp', hc1, w248751 p1 c0 hp]; rfl
    · rw [w873179, Option.bind_eq_some_iff] at h
      obtain ⟨p, hp, h⟩ := h
      rw [w873179, Option.bind_eq_some_iff] at h
      obtain ⟨p', hp', h⟩ := h
      rw [w155664] at h
      have hk' := ((hM3 p'.1).key p'.2 s h.1).1
      change c2 p' = w705562 b s at hk'
      rw [w009678, w248751 p2 c1 hp', hc1, w248751 p1 c0 hp] at hk'
      rw [w808528 hk', w042790 (s.1.isLt.trans_le w287275)]
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    rw [← hn]
    have w456038 : B * π * (b + 1) ≤ B * π * (T + 1) ^ 4 := Nat.mul_le_mul_left _ (by omega)
    have w475049 : B * π * (T + 1) ^ 3 ≤ B * π * (T + 1) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
    have w303567 : B * π * (T + 1) ^ 4 ≤ q ^ 2 * (B * π * (T + 1) ^ 4) := Nat.le_mul_of_pos_left _ (by positivity)
    generalize B * π = X at w456038 w475049 w303567 ⊢
    generalize (T + 1) ^ 4 = Y at w456038 w475049 w303567 ⊢
    generalize (T + 1) ^ 3 = Z at w456038 w475049 w303567 ⊢
    generalize q ^ 2 = Q at w456038 w475049 w303567 ⊢
    nlinarith [Nat.zero_le (X * Y)]

end
end w357961.v810778.w877358
