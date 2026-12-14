module
public import P.M50767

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

namespace w432953
open v900361
variable [Val] {ι J J' R w613442 P W₀ : Type} [Fintype J] [Fintype J'] [Fintype R] {T s w k i₀ σ : ℕ}

lemma w646394 {s : J → ℕ} {p : J → (ι → F) → Prop} (h : ∀ j, w516496 (s j) fun x => v777704 (p j x)) :
    w516496 (∑ j, s j) fun x => v777704 (∀ j, p j x) := by
  exact (w516496.w453232 h).mono le_rfl fun x => w781523 _

lemma w353229 {s : J → ℕ} {Θ : J → (v188849 T → ι → F) → w654877} (h : ∀ j, w851932 (s j) (Θ j)) :
    w851932 (∑ j, s j) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, w851932 (∑ j ∈ S, s j) fun x => ∏ j ∈ S, Θ j x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact w322627 (v708981.loc (w051011 (s := 0))) (by simp) fun x => by simp
    | insert a S ha ih =>
      exact w322627 (v708981.mul (h a) ih) (by rw [Finset.sum_insert ha]) fun x => Finset.prod_insert ha
  exact key univ

lemma w337802 [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, w843220 (a · j)) (ho : w843220 o) :
    w516496 (5 * card J + 1) fun x => v777704 (o x = 1 ↔ ∃ j, a x j = 1) := by
  have H := w285766.w452360 (card J) (a := fun _ _ => 0) (b := fun x i => a x ((Fintype.equivFin J).symm i))
    (ci := fun _ => 0) (co := o) (fun _ => Comp.w843220.const 0) (fun i => ha _) (Comp.w843220.const 0) ho
  refine w987486 H fun x => w279204 (iff_congr Iff.rfl ?_)
  have z : ∀ {n} (b : Fin n → F), w733006 b = 0 ↔ b = fun _ => 0 := fun b => by
    rw [← w323031.eq_iff, show w733006 (fun _ : Fin _ => (0 : F)) = 0 by simp [w410035]]
  rw [show w733006 (fun _ : Fin (card J) => (0 : F)) = 0 from (z _).2 rfl]
  simp only [zero_ne_one, and_false, or_false, Nat.pos_iff_ne_zero, ne_eq, z, funext_iff, not_forall]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨Fintype.equivFin J i, by simp [hi]⟩
  · rintro ⟨j, hj⟩; exact ⟨_, (w506225 _).resolve_left hj⟩

lemma w752732 [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, w843220 (a · j)) (ho : w843220 o)
    (w513829 : card J < 2 ^ w) : w516496 (1006 * (card J + w + 1)) fun x => v777704 (o x = 1 ↔ σ < wt (a x)) := by
  have hm : min σ (card J) < 2 ^ w := lt_of_le_of_lt (min_le_right _ _) w513829
  have hW := w846913 (ι := ι ⊕ Fin w) (J := J) (w := w) (a := fun y j => a (fun i => y (.inl i)) j)
    (o := fun y i => y (.inr i)) (fun j => (ha j).w876644 _) (fun i => Comp.w843220.v910903 _)
  have hC := w285766.w452360 w (ι := ι ⊕ Fin w) (a := fun _ => w687516 w (min σ (card J))) (b := fun y i => y (.inr i))
    (ci := fun _ => 0) (co := fun y => o fun i => y (.inl i)) (fun _ => Comp.w843220.const _)
    (fun _ => Comp.w843220.v910903 _) (Comp.w843220.const 0) (ho.w876644 _)
  have H := w243959 (q := fun x => o x = 1 ↔ σ < wt (a x)) (w782360 hW hC) (fun x => w687516 w (wt (a x)))
    fun x b => by
      have hJx : wt (a x) ≤ card J := Finset.card_le_univ _
      have hw : wt (a x) < 2 ^ w := lt_of_le_of_lt hJx w513829
      show (w733006 b = wt (a x) ∧ (o x = 1 ↔ w733006 (w687516 w (min σ (card J))) < w733006 b ∨
        w733006 (w687516 w (min σ (card J))) = w733006 b ∧ (0 : F) = 1)) ↔ _
      simp only [w042790 hm, zero_ne_one, and_false, or_false]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨w348184 h1, h2.trans ?_⟩
        rw [h1]; omega
      · rintro ⟨rfl, h2⟩
        refine ⟨w042790 hw, h2.trans ?_⟩
        rw [w042790 hw]; omega
  exact w550935 H (by simp only [Fintype.card_fin]; omega)

def v983668 (i₀ : ℕ) (j : Fin k × Bool) : ℕ × Bool := (i₀ + j.1, j.2)
abbrev v996760 (w501155 : R → Option (ℕ × Bool)) (j : ℕ × Bool) := {r // w501155 r = some j}

variable {w501155 : R → Option (ℕ × Bool)}
lemma w953710 (κ : R → F) (j) : w361913 w501155 κ j = wt fun r : v996760 w501155 j => κ r := by
  simp only [w361913, wt, ← Fintype.card_subtype]
  exact (Fintype.card_congr
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun r => w501155 r = some j) (fun r => κ r = 1))).symm
lemma w387467 : ∑ j : Fin k × Bool, card (v996760 w501155 (v983668 i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
  rintro ⟨i, r, hr⟩ ⟨i', r', hr'⟩ (h : r = r')
  subst h
  have e : v983668 i₀ i = v983668 i₀ i' := Option.some_injective _ (hr.symm.trans hr')
  simp only [v983668, Prod.mk.injEq, add_right_inj] at e
  have hi : i = i' := Prod.ext (Fin.ext e.1) e.2
  subst hi; rfl
lemma w160573 (hl : ∀ r j, w501155 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (j : ℕ × Bool) :
    (∀ κ, w361913 w501155 κ j = 0) ∨ ∃ i : Fin k × Bool, v983668 i₀ i = j := by
  by_cases h : i₀ ≤ j.1 ∧ j.1 < i₀ + k
  · exact Or.inr ⟨(⟨j.1 - i₀, by omega⟩, j.2), Prod.ext (show i₀ + (j.1 - i₀) = j.1 by omega) rfl⟩
  · left; intro κ
    simp only [w361913, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro r - ⟨hr, -⟩
    exact h (hl r j hr)
lemma w857038 (hl : ∀ r j, w501155 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : R → F) :
    ¬ w767388 σ w501155 κ ↔ ∃ i : Fin k × Bool, σ < w361913 w501155 κ (v983668 i₀ i) := by
  simp only [w767388, not_forall, not_le]
  constructor
  · rintro ⟨j, hj⟩
    rcases w160573 hl j with h | ⟨i, rfl⟩
    · rw [h κ] at hj; exact absurd hj (Nat.not_lt_zero _)
    · exact ⟨i, hj⟩
  · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
lemma w211453 (hl : ∀ r j, w501155 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : J → R → F) :
    (∀ j, ∑ q, w361913 w501155 (κ q) j ≤ σ) ↔ ∀ i : Fin k × Bool, ∑ q, w361913 w501155 (κ q) (v983668 i₀ i) ≤ σ := by
  refine ⟨fun h i => h _, fun h j => ?_⟩
  rcases w160573 hl j with h0 | ⟨i, rfl⟩
  · simp [h0]
  · exact h i

lemma w650698 {σ₁ N : ℕ} (hl : ∀ r j, w501155 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (h : 2 * k * σ ≤ σ₁ * N)
    {κ : J → R → F} (hκ : ∀ j, ∑ q, w361913 w501155 (κ q) j ≤ σ) : v990159 (fun q => ¬ w767388 σ₁ w501155 (κ q)) ≤ N := by
  have h1 : (σ₁ + 1) * v990159 (fun q => ¬ w767388 σ₁ w501155 (κ q)) ≤
      ∑ q, ∑ i : Fin k × Bool, w361913 w501155 (κ q) (v983668 i₀ i) := by
    unfold v990159
    rw [mul_comm, ← smul_eq_mul]
    refine le_trans (Finset.card_nsmul_le_sum _ (fun q => ∑ i : Fin k × Bool, w361913 w501155 (κ q) (v983668 i₀ i)) _
      fun q hq => ?_) (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    have hq' : ¬ w767388 σ₁ w501155 (κ q) := by simpa using hq
    obtain ⟨i, hi⟩ := (w857038 hl _).1 hq'
    exact le_trans hi (Finset.single_le_sum (f := fun i => w361913 w501155 (κ q) (v983668 i₀ i))
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  have h2 : ∑ q, ∑ i : Fin k × Bool, w361913 w501155 (κ q) (v983668 i₀ i) ≤ 2 * k * σ := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ i : Fin k × Bool, σ := Finset.sum_le_sum fun i _ => hκ _
      _ = 2 * k * σ := by simp [mul_comm]
  by_contra H
  push Not at H
  nlinarith

lemma w728454 [Nonempty ι] (hl : ∀ r j, w501155 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hR : card R < 2 ^ w)
    {κ : (ι → F) → R → F} {o : (ι → F) → F} (hκ : ∀ r, w843220 (κ · r)) (ho : w843220 o) :
    w516496 (3000 * (card R + (k + 1) * (w + 1))) fun x => v777704 (o x = 1 ↔ ¬ w767388 σ w501155 (κ x)) := by
  have H1 := w646394 (ι := ι ⊕ (Fin k × Bool)) fun i : Fin k × Bool =>
    w752732 (σ := σ) (J := v996760 w501155 (v983668 i₀ i)) (w := w) (a := fun y r => κ (fun j => y (.inl j)) r.1)
      (o := fun y => y (.inr i)) (fun r => (hκ r.1).w876644 _) (Comp.w843220.v910903 _)
      (lt_of_le_of_lt (Fintype.card_subtype_le _) hR)
  have H2 := w337802 (ι := ι ⊕ (Fin k × Bool)) (a := fun y i => y (.inr i)) (o := fun y => o fun j => y (.inl j))
    (fun i => Comp.w843220.v910903 _) (ho.w876644 _)
  have H := w243959 (q := fun x => o x = 1 ↔ ¬ w767388 σ w501155 (κ x)) (w782360 H1 H2)
    (fun x i => v777704 (σ < w361913 w501155 (κ x) (v983668 i₀ i))) fun x b => by
      show ((∀ i, b i = 1 ↔ σ < wt fun r : v996760 w501155 (v983668 i₀ i) => κ x r) ∧ (o x = 1 ↔ ∃ i, b i = 1)) ↔ _
      simp only [← w953710, w857038 hl, funext_iff, w381184]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (exists_congr h1)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (exists_congr h1).symm⟩
  refine w550935 H ?_
  have hs := w387467 (w501155 := w501155) (k := k) (i₀ := i₀)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  nlinarith

lemma w741851 {Q : Type} [Fintype Q] (hl : ∀ r j, w501155 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k)
    (hQ : card Q * card R ≤ 2 ^ T) {κ : (ι → F) → Q → R → F} (hκ : ∀ q r, w843220 (κ · q r)) :
    w851932 (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x : v188849 T → ι → F =>
      v777704 (∀ j, ∑ q : v188849 T × Q, w361913 w501155 (κ (x q.1) q.2) j ≤ σ) := by
  have hb : ∀ i : Fin k × Bool, w851932 (10 ^ 5 * (card (Q × v996760 w501155 (v983668 i₀ i)) + (T + 1) ^ 2))
      fun x : v188849 T → ι → F => v777704 (∑ g, wt (fun p : Q × v996760 w501155 (v983668 i₀ i) => κ (x g) p.1 p.2.1) ≤ σ) :=
    fun i => by
      have hc : card (Q × v996760 w501155 (v983668 i₀ i)) ≤ 2 ^ T := by
        rw [Fintype.card_prod]
        exact le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)) hQ
      exact w524934 (ι := ι) (T := T) (J := Q × v996760 w501155 (v983668 i₀ i)) (a := fun x p => κ x p.1 p.2.1)
        (fun p => hκ _ _) σ hc
  have w254539 : ∀ {A B : Type} [Fintype A] [Fintype B] (f : A → B → F),
      wt (fun p : A × B => f p.1 p.2) = ∑ a, wt (f a) := by
    intro A B _ _ f
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  refine w322627 (w353229 hb) ?_ fun x => ?_
  · have hs := w387467 (w501155 := w501155) (k := k) (i₀ := i₀)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    nlinarith
  · rw [w781523]
    refine w279204 ((w211453 hl (fun q : v188849 T × Q => κ (x q.1) q.2)).trans (forall_congr' fun i => ?_))
    rw [Fintype.sum_prod_type]
    simp only [w953710]
    exact iff_of_eq (congrArg (· ≤ σ) (Finset.sum_congr rfl fun g _ =>
      (w254539 fun (q : Q) (r : v996760 w501155 (v983668 i₀ i)) => κ (x g) q r).symm))

def v775217 (e : w613442 ≃ Fin w) (n : ℕ) (t : w613442) : F := w687516 w n (e t)
lemma w872737 (e : w613442 ≃ Fin w) {n : ℕ} (h : n < 2 ^ w) (t : w613442 → F) :
    t = v775217 e n ↔ w733006 (fun i => t (e.symm i)) = n := by
  constructor
  · rintro rfl
    simp only [v775217, Equiv.apply_symm_apply]
    exact w042790 h
  · intro ht
    funext t'
    simpa [v775217] using congrFun (w348184 ht) (e t')
lemma w626759 (e : w613442 ≃ Fin w) {N : ℕ} (h : N ≤ 2 ^ w) : ∀ a < N, ∀ b < N, v775217 e a = v775217 e b → a = b := by
  intro a ha b hb hab
  have h1 := (w872737 e (lt_of_lt_of_le ha h) (v775217 e a)).1 rfl
  have h2 := (w872737 e (lt_of_lt_of_le hb h) (v775217 e a)).1 hab
  exact h1.symm.trans h2

lemma w368529 [Nonempty ι] [Fintype w613442] (e : w613442 ≃ Fin w) (w513829 : card J < 2 ^ w) (hJ' : card J' ≤ 2 ^ w)
    {c : (ι → F) → J → Bool ⊕ w613442 → F} {c' : (ι → F) → J' → Bool ⊕ w613442 → F} (hc : ∀ j t, w843220 (c · j t))
    (hc' : ∀ j t, w843220 (c' · j t)) :
    w516496 (10 * (card J + card J' + 1) * (w + 1)) fun x => v777704 (w678231 (v775217 e) (c x) (c' x)) := by
  have w216465 : card w613442 = w := by simpa using Fintype.card_congr e
  have Hc := w646692 (ι := ι ⊕ Fin (card J + 1) × Fin w) (J := J) (w := w)
    (act := fun y j => c (fun i => y (.inl i)) j (.inl true)) (r := fun y t k => y (.inr (t, k)))
    (fun j => (hc j _).w876644 _) (fun t k => Comp.w843220.v910903 _)
  have Hn : ∀ j : J, w516496 (1 + card w613442) fun y : ι ⊕ Fin (card J + 1) × Fin w → F =>
      v777704 (c (fun i => y (.inl i)) j (.inl false) = 0 ∧
        ∀ t, c (fun i => y (.inl i)) j (.inr t) = y (.inr (Fin.castSucc (Fintype.equivFin J j), e t))) :=
    fun j => w782360 (w722664 (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c (fun i => y (.inl i)) j (.inl false)) ((hc j _).w876644 _)
        (Comp.w843220.const 0) (Comp.w843220.const 0) fun a _ _ => a = 0)
      (w987486 (w174327 (K := w613442) (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => c (fun i => y (.inl i)) j (.inr t))
        (g := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => y (.inr (Fin.castSucc (Fintype.equivFin J j), e t))) (fun t => (hc j _).w876644 _)
        (fun t => Comp.w843220.v910903 _)) fun y => w279204 funext_iff.symm)
  have w357067 : ∀ j' : J', w516496 (1 + (card w613442 + (5 * w + 1))) fun y : ι ⊕ Fin (card J + 1) × Fin w → F =>
      v777704 (c' (fun i => y (.inl i)) j' (.inl false) = 1 ∧
        (∀ t, c' (fun i => y (.inl i)) j' (.inr t) = w687516 w (w642591 j') (e t)) ∧
        (c' (fun i => y (.inl i)) j' (.inl true) = 1 ↔
          w733006 (w687516 w (w642591 j')) < w733006 (fun i => y (.inr (Fin.last _, i))) ∨
          w733006 (w687516 w (w642591 j')) = w733006 (fun i => y (.inr (Fin.last _, i))) ∧ (0 : F) = 1)) :=
    fun j' => w782360 (w722664 (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c' (fun i => y (.inl i)) j' (.inl false)) ((hc' j' _).w876644 _)
        (Comp.w843220.const 0) (Comp.w843220.const 0) fun a _ _ => a = 1)
      (w782360 (w987486 (w174327 (K := w613442) (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => c' (fun i => y (.inl i)) j' (.inr t))
          (g := fun _ t => w687516 w (w642591 j') (e t)) (fun t => (hc' j' _).w876644 _) (fun t => Comp.w843220.const _))
          fun y => w279204 funext_iff.symm)
        (w285766.w452360 w (a := fun _ => w687516 w (w642591 j')) (b := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) i => y (.inr (Fin.last _, i)))
          (ci := fun _ => 0) (co := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c' (fun i => y (.inl i)) j' (.inl true)) (fun _ => Comp.w843220.const _)
          (fun _ => Comp.w843220.v910903 _) (Comp.w843220.const 0) ((hc' j' _).w876644 _)))
  have H := w505707 (G := Fin (card J + 1)) (w := w)
    (v := fun x g => w130284 (fun j => c x j (.inl true) = 1) g)
    (fun x g => lt_of_le_of_lt (Finset.card_le_univ _) w513829)
    (p := fun x n => (∀ j, c x j (.inl false) = 0 ∧
        ∀ t, c x j (.inr t) = w687516 w (n (Fin.castSucc (Fintype.equivFin J j))) (e t)) ∧
      ∀ j', c' x j' (.inl false) = 1 ∧ (∀ t, c' x j' (.inr t) = w687516 w (w642591 j') (e t)) ∧
        (c' x j' (.inl true) = 1 ↔ w642591 j' < n (Fin.last _)))
    Hc (w987486 (w782360 (w624417 Hn) (w624417 w357067)) fun y => w279204 ?_)
  · refine w550935 (w987486 H fun x => w279204 ?_) ?_
    · have hrk : ∀ j, v857391 (fun j => c x j (.inl true) = 1) j =
          w130284 (fun j => c x j (.inl true) = 1) (Fintype.equivFin J j) := fun j => rfl
      have w621878 : w130284 (fun j => c x j (.inl true) = 1) (card J) = v990159 fun j => c x j (.inl true) = 1 := by
        rw [w419078]; unfold v990159; convert rfl
      simp only [w678231, w799123, w060179, funext_iff, Sum.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr,
        Bool.cond_true, Bool.cond_false, v775217, w200800, Fin.val_castSucc, Fin.val_last, w621878, w381184, hrk,
        forall_and, and_true]
      tauto
    · simp only [Fintype.card_fin, w216465]
      nlinarith
  · have hb : ∀ g i, y (.inr (g, i)) = w687516 w (w733006 fun i => y (.inr (g, i))) i := fun g i => congrFun (w348184 (a := fun i => y (.inr (g, i))) rfl) i
    have w721173 : ∀ j' : J', w642591 j' < 2 ^ w := fun j' => lt_of_lt_of_le (w229191 j') hJ'
    simp only [w042790 (w721173 _), zero_ne_one, and_false, or_false]
    simp only [← hb]

variable [Fintype P] [Fintype W₀] {w283858 : (P ⊕ W₀ → F) → w654877} {a : (ι → F) → F} {p : (ι → F) → P → F}
  {y : (ι → F) → W₀ → F}
lemma w189750 [Nonempty ι] (h : w646382 s w283858) (ha : w843220 a) (hp : ∀ i, w843220 (p · i)) (hy : ∀ i, w843220 (y · i)) :
    w516496 (10 * card W₀ + 10 * s) fun x => w117493 w283858 (a x) (p x) (y x) := by
  have hl : ∀ i, w843220 fun x => Sum.elim (p x) (y x) i := by
    rintro (i | i)
    exacts [hp i, hy i]
  exact w987486 (w242364 ha (w174327 hy fun _ => Comp.w843220.const 0) ((w516496.lift h).comp hl)) fun x => rfl
lemma w919392 [Nonempty ι] (h : w646382 s w283858) (ha : w843220 a) (hp : ∀ i, w843220 (p · i)) (hy : ∀ i, w843220 (y · i)) :
    w516496 (10 * s + 10 * (card P + card W₀)) fun x => w346881 w283858 (a x) (p x) (y x) := by
  have hl : ∀ i, w843220 fun x => Sum.elim (p x) (y x) i := by
    rintro (i | i)
    exacts [hp i, hy i]
  exact w987486 (w242364 ha ((w516496.lift h).comp hl)
    (w782360 (w174327 hp fun _ => Comp.w843220.const 0) (w174327 hy fun _ => Comp.w843220.const 0))) fun x => rfl

end w432953
end
end w357961.v810778
