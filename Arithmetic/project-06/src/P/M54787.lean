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
    w516496 (∑ j, s j) fun x => v777704 (∀ j, p j x) := w987486 (w516496.w453232 h) fun _ => (w781523 _).symm

lemma w353229 {s : J → ℕ} {Θ : J → (v188849 T → ι → F) → w654877} (h : ∀ j, w851932 (s j) (Θ j)) :
    w851932 (∑ j, s j) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, w851932 (∑ j ∈ S, s j) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact w322627 (v708981.loc (w051011 (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih => exact w322627 (v708981.mul (h j) ih) (by simp [hj]) fun _ => prod_insert hj
  exact key univ

lemma w337802 [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, w843220 (a · j)) (ho : w843220 o) :
    w516496 (5 * card J + 1) fun x => v777704 (o x = 1 ↔ ∃ j, a x j = 1) := by
  let e := (Fintype.equivFin J).symm
  refine w987486 (v810778.w285766.w452360 (card J) (a := fun _ => 0) (fun _ => w843220.const _) (fun i => ha (e i)) (w843220.const 0) ho)
    fun x => w279204 (iff_congr Iff.rfl ?_)
  have z : w733006 (0 : Fin (card J) → F) = 0 := by simp [w410035]
  simp only [zero_ne_one, and_false, or_false, z, pos_iff_ne_zero]
  rw [← z, w323031.ne_iff, Function.ne_iff, e.surjective.exists]
  exact exists_congr fun i => by rcases w506225 (a x (e i)) with h | h <;> simp [h]

lemma w752732 [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, w843220 (a · j)) (ho : w843220 o)
    (w513829 : card J < 2 ^ w) : w516496 (1006 * (card J + w + 1)) fun x => v777704 (o x = 1 ↔ σ < wt (a x)) := by
  have le : ∀ x, wt (a x) ≤ card J := fun x => card_le_univ _
  refine w550935 (w243959 (B := Fin w) (w782360 (w846913 (fun j => (ha j).w876644 Sum.inl) fun i => w843220.v910903 (.inr i))
    (v810778.w285766.w452360 w (fun i => w843220.const (w687516 w (min σ (card J)) i)) (fun i => w843220.v910903 (.inr i)) (w843220.const 0)
      (ho.w876644 Sum.inl))) (fun x => w687516 w (wt (a x))) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false,
    w042790 ((min_le_right σ _).trans_lt w513829)]
  have e : w733006 u = wt (a x) ↔ u = w687516 w (wt (a x)) := ⟨w348184, fun h => h ▸ w042790 ((le x).trans_lt w513829)⟩
  rw [← e]
  refine and_congr_right fun h => iff_congr Iff.rfl ?_
  have h' : w733006 u = wt (a x) := h
  have := le x
  change min σ (card J) < w733006 u ↔ σ < wt (a x)
  omega

def v983668 (i₀ : ℕ) (j : Fin k × Bool) : ℕ × Bool := (i₀ + j.1, j.2)
abbrev v996760 (w501155 : R → Option (ℕ × Bool)) (j : ℕ × Bool) := {r // w501155 r = some j}

variable {w501155 : R → Option (ℕ × Bool)}
lemma w953710 (κ : R → F) (j) : w361913 w501155 κ j = wt fun r : v996760 w501155 j => κ r := by
  rw [w361913, wt]
  exact (card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext)
    fun r h => by simpa [and_comm] using h).symm
lemma w387467 : ∑ j : Fin k × Bool, card (v996760 w501155 (v983668 i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
  rintro ⟨j, r, h⟩ ⟨j', r', h'⟩ (rfl : r = r')
  have e := Option.some.inj (h.symm.trans h')
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain rfl : j = j' := Prod.ext (Fin.ext (Nat.add_left_cancel e1)) e2
  rfl
lemma w160573 (hl : ∀ r j, w501155 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (j : ℕ × Bool) :
    (∀ κ, w361913 w501155 κ j = 0) ∨ ∃ i : Fin k × Bool, v983668 i₀ i = j := by
  by_cases h : ∃ r, w501155 r = some j
  · obtain ⟨r, h⟩ := h
    have := hl r j h
    exact .inr ⟨(⟨j.1 - i₀, by omega⟩, j.2), Prod.ext (by simp only [v983668]; omega) rfl⟩
  · exact .inl fun κ => card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ q => h ⟨r, q.1⟩)
lemma w857038 (hl : ∀ r j, w501155 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : R → F) :
    ¬ w767388 σ w501155 κ ↔ ∃ i : Fin k × Bool, σ < w361913 w501155 κ (v983668 i₀ i) := by
  simp only [w767388, not_forall, not_le]
  refine ⟨fun ⟨j, h⟩ => ?_, fun ⟨i, h⟩ => ⟨_, h⟩⟩
  obtain e | ⟨i, rfl⟩ := w160573 hl j
  exacts [absurd h (by simp [e]), ⟨i, h⟩]
lemma w211453 (hl : ∀ r j, w501155 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : J → R → F) :
    (∀ j, ∑ q, w361913 w501155 (κ q) j ≤ σ) ↔ ∀ i : Fin k × Bool, ∑ q, w361913 w501155 (κ q) (v983668 i₀ i) ≤ σ := by
  refine ⟨fun h i => h _, fun h j => ?_⟩
  obtain e | ⟨i, rfl⟩ := w160573 hl j
  exacts [by simp [e], h i]

lemma w650698 {σ₁ N : ℕ} (hl : ∀ r j, w501155 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (h : 2 * k * σ ≤ σ₁ * N)
    {κ : J → R → F} (hκ : ∀ j, ∑ q, w361913 w501155 (κ q) j ≤ σ) : v990159 (fun q => ¬ w767388 σ₁ w501155 (κ q)) ≤ N := by
  refine Nat.le_of_mul_le_mul_left (c := σ₁ + 1) ?_ σ₁.succ_pos
  calc (σ₁ + 1) * v990159 (fun q => ¬ w767388 σ₁ w501155 (κ q))
      ≤ ∑ q, ∑ i : Fin k × Bool, w361913 w501155 (κ q) (v983668 i₀ i) := by
        rw [v990159, card_filter, mul_sum]
        refine sum_le_sum fun q _ => ?_
        split_ifs with a
        · simp
        · obtain ⟨i, hi⟩ := (w857038 hl _).1 a
          exact (mul_one _).le.trans (hi.succ_le.trans
            (single_le_sum (f := fun i => w361913 w501155 (κ q) (v983668 i₀ i)) (fun _ _ => zero_le) (mem_univ i)))
    _ ≤ ∑ i : Fin k × Bool, σ := by rw [sum_comm]; exact sum_le_sum fun i _ => hκ _
    _ ≤ (σ₁ + 1) * N := by simp; nlinarith

lemma w728454 [Nonempty ι] (hl : ∀ r j, w501155 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hR : card R < 2 ^ w)
    {κ : (ι → F) → R → F} {o : (ι → F) → F} (hκ : ∀ r, w843220 (κ · r)) (ho : w843220 o) :
    w516496 (3000 * (card R + (k + 1) * (w + 1))) fun x => v777704 (o x = 1 ↔ ¬ w767388 σ w501155 (κ x)) := by
  refine w550935 (w243959 (B := Fin k × Bool) (w782360 (w646394 fun i => w752732 (σ := σ)
    (fun r : v996760 w501155 (v983668 i₀ i) => (hκ r).w876644 Sum.inl) (w843220.v910903 (.inr i)) ((Fintype.card_subtype_le _).trans_lt hR))
    (w337802 (fun i => w843220.v910903 (.inr i)) (ho.w876644 Sum.inl))) (fun x i => v777704 (σ < w361913 w501155 (κ x) (v983668 i₀ i)))
    fun x u => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← w953710, funext_iff, w381184, w857038 hl]
    exact and_congr_right fun h => by simp only [h]
  · have := w387467 (w501155 := w501155) (k := k) (i₀ := i₀)
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith [Nat.zero_le (k * w)]

lemma w741851 {Q : Type} [Fintype Q] (hl : ∀ r j, w501155 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k)
    (hQ : card Q * card R ≤ 2 ^ T) {κ : (ι → F) → Q → R → F} (hκ : ∀ q r, w843220 (κ · q r)) :
    w851932 (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x : v188849 T → ι → F =>
      v777704 (∀ j, ∑ q : v188849 T × Q, w361913 w501155 (κ (x q.1) q.2) j ≤ σ) := by
  refine w322627 (w353229 fun i : Fin k × Bool => w524934 (J := Q × v996760 w501155 (v983668 i₀ i))
    (fun p => hκ p.1 p.2) σ ?_) ?_ fun x => ?_
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)).trans hQ
  · have := Nat.mul_le_mul_left (card Q) (w387467 (w501155 := w501155) (k := k) (i₀ := i₀))
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith
  · rw [w781523, w211453 hl]
    simp only [w953710, wt, card_filter, Fintype.sum_prod_type]

def v775217 (e : w613442 ≃ Fin w) (n : ℕ) (t : w613442) : F := w687516 w n (e t)
lemma w872737 (e : w613442 ≃ Fin w) {n : ℕ} (h : n < 2 ^ w) (t : w613442 → F) :
    t = v775217 e n ↔ w733006 (fun i => t (e.symm i)) = n := by
  refine ⟨fun q => by simpa [q, v775217] using w042790 h, fun q => funext fun i => ?_⟩
  simpa [v775217] using congrFun (w348184 q) (e i)
lemma w626759 (e : w613442 ≃ Fin w) {N : ℕ} (h : N ≤ 2 ^ w) : ∀ a < N, ∀ b < N, v775217 e a = v775217 e b → a = b :=
  fun a ha b hb q => ((w872737 e (ha.trans_le h) _).1 rfl).symm.trans ((w872737 e (hb.trans_le h) _).1 q)

lemma w368529 [Nonempty ι] [Fintype w613442] (e : w613442 ≃ Fin w) (w513829 : card J < 2 ^ w) (hJ' : card J' ≤ 2 ^ w)
    {c : (ι → F) → J → Bool ⊕ w613442 → F} {c' : (ι → F) → J' → Bool ⊕ w613442 → F} (hc : ∀ j t, w843220 (c · j t))
    (hc' : ∀ j t, w843220 (c' · j t)) :
    w516496 (10 * (card J + card J' + 1) * (w + 1)) fun x => v777704 (w678231 (v775217 e) (c x) (c' x)) := by
  have lt : ∀ (S : J → Prop) t, w130284 S t < 2 ^ w := fun S t => (card_le_univ _).trans_lt w513829
  have v : ∀ t, w843220 fun x : ι ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => w843220.v910903 _
  refine (w505707 (G := Fin (card J + 1)) (v := fun x g => w130284 (c x · (.inl true) = 1) g) (fun x g => lt _ _)
    (p := fun x n => (∀ j, c x j (.inl false) = 0 ∧
        w733006 (fun i => c x j (.inr (e.symm i))) = n (Fintype.equivFin J j).castSucc) ∧
      ∀ j, (c' x j (.inl false) = 1 ∧ (fun t => c' x j (.inr t)) = v775217 e (w642591 j)) ∧
        (c' x j (.inl true) = 1 ↔ w642591 j < n (.last _)))
    (w646692 (fun j => (hc j _).w876644 Sum.inl) fun t i => v (t, i))
    (w987486 (w782360
      (w624417 fun j => w782360 (w722664 ((hc j (.inl false)).w876644 Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 0)
        (w174327 (fun i => (hc j (.inr (e.symm i))).w876644 Sum.inl) fun i => v ((Fintype.equivFin J j).castSucc, i)))
      (w624417 fun j => w782360
        (w782360 (w722664 ((hc' j (.inl false)).w876644 Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 1)
          (w174327 (fun t => (hc' j (.inr t)).w876644 Sum.inl) fun t => .const (v775217 e (w642591 j) t)))
        (v810778.w285766.w452360 w (fun i => .const (w687516 w (w642591 j) i)) (fun i => v (.last _, i)) (.const 0)
          ((hc' j (.inl true)).w876644 Sum.inl)))) fun x => ?_)).mono ?_ fun x => w279204 ?_
  · simp only [w323031.eq_iff, zero_ne_one, and_false, or_false, w042790 ((w229191 _).trans_le hJ')]
  · simp only [Fintype.card_fin, Fintype.card_congr e]
    nlinarith [Nat.zero_le (card J * w), Nat.zero_le (card J' * w)]
  · have e1 : ∀ (S : J → Prop) j, w130284 S (Fintype.equivFin J j).castSucc = v857391 S j := fun _ _ => rfl
    have e2 : ∀ S : J → Prop, w130284 S (Fin.last (card J)) = v990159 S := w419078
    have w815567 : ∀ (S : J → Prop) j, v857391 S j < 2 ^ w := fun S j => lt S (Fintype.equivFin J j)
    simp only [e1, e2, ← fun S j => w872737 e (w815567 S j) fun t => c x j (.inr t)]
    simp only [w678231, funext_iff, w799123, w060179, Sum.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr, cond, w200800,
      and_true, w381184]
    exact and_congr Iff.rfl (forall_congr' fun j => by tauto)

variable [Fintype P] [Fintype W₀] {w283858 : (P ⊕ W₀ → F) → w654877} {a : (ι → F) → F} {p : (ι → F) → P → F}
  {y : (ι → F) → W₀ → F}
lemma w189750 [Nonempty ι] (h : w646382 s w283858) (ha : w843220 a) (hp : ∀ i, w843220 (p · i)) (hy : ∀ i, w843220 (y · i)) :
    w516496 (10 * card W₀ + 10 * s) fun x => w117493 w283858 (a x) (p x) (y x) :=
  w242364 ha (w174327 hy fun _ => .const 0) ((w516496.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
lemma w919392 [Nonempty ι] (h : w646382 s w283858) (ha : w843220 a) (hp : ∀ i, w843220 (p · i)) (hy : ∀ i, w843220 (y · i)) :
    w516496 (10 * s + 10 * (card P + card W₀)) fun x => w346881 w283858 (a x) (p x) (y x) :=
  w242364 ha ((w516496.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
    (w782360 (w174327 hp fun _ => .const 0) (w174327 hy fun _ => .const 0))

end w432953
end
end w357961.v810778
