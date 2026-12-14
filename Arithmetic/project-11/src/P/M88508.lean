module

public import P.M76094
public import P.M50631
import P.M96772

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
variable [V : Val]
variable {ι κ I : Type} {s s' α α' T D lo hi x : ℕ}

lemma w107230.w847700 (f : w107230) (hV : V.v364617 D lo hi) (v) : w225675 D (f.ev v) ≤ 2 := by
  rcases f with f | c
  · exact (w849728.coe _).w847700.trans one_le_two
  · simp only [w107230.ev, Sum.elim_inr]
    split_ifs
    exacts [w496053 ((hV _).2.2 _), by simp]
lemma w107230.f670928 (f : w107230) (hV : V.v364617 D lo hi) (v) : w988864 lo hi (f.ev v) := by
  rcases f with f | c
  · exact (w849728.coe _).f670928
  · simp only [w107230.ev, Sum.elim_inr]
    split_ifs
    exacts [w468855 _ (hV _).1 (hV _).2.1, w849728.v122109.f670928]

lemma w516496.w847700 {Φ : (ι → F) → w654877} (h : w516496 s Φ) (hV : V.v364617 D lo hi) (x) : w225675 D (Φ x) ≤ 2 ^ (2 * s) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have term : ∀ a : A → F, w225675 D (∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)) ≤ 2 ^ s := fun a =>
    calc _ ≤ _ := w493967 ..
      _ ≤ ∏ _c : C, (2 : ℝ) := prod_le_prod₀ (fun _ _ => w603083 ..) fun c _ => (rel c).w847700 hV _
      _ ≤ 2 ^ s := by rw [prod_const, card_univ]; exact pow_le_pow_right₀ one_le_two h2
  rw [h3]
  calc _ ≤ _ := w645316 ..
    _ ≤ ∑ _a : A → F, (2 : ℝ) ^ s := sum_le_sum fun a _ => term a
    _ = 2 ^ card A * 2 ^ s := by simp
    _ ≤ 2 ^ s * 2 ^ s := by gcongr; exact one_le_two
    _ = _ := by rw [← pow_add, two_mul]
lemma w516496.f670928 {Φ : (ι → F) → w654877} (h : w516496 s Φ) (hV : V.v364617 D lo hi) (x) : w988864 lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, h3⟩ := h
  rw [h3]
  exact w988864.v078602 fun a _ => w988864.v227210 fun c _ => (rel c).f670928 hV _
omit V in
lemma Val.w081284 : Val.v509967.v364617 D lo hi := fun t => t.elim

lemma w846913 [Nonempty ι] {J : Type} [Fintype J] {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F}
    (ha : ∀ j, w843220 (a · j)) (ho : ∀ i, w843220 (o · i)) :
    w516496 (1000 * (card J + w + 1)) fun x => v777704 (w733006 (o x) = wt (a x)) :=
  w550935 (v074912.v655071 ha ho) (by omega)
lemma w686888 [Nonempty ι] {J : Type} [Fintype J] {v w : ℕ} {a : (ι → F) → J → Fin v → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, w843220 (a · j i)) (ho : ∀ i, w843220 (o · i)) :
    w516496 (1000 * (card J * (v + 1) + w + 1)) fun x => v777704 (w733006 (o x) = ∑ j, w733006 (a x j)) :=
  w550935 (v074912.w941198 ha ho) (by omega)
lemma w524934 {J : Type} [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, w843220 (a · j)) (σ : ℕ)
    (w513829 : card J ≤ 2 ^ T) : w851932 (10 ^ 5 * (card J + (T + 1) ^ 2)) fun x : v188849 T → ι → F =>
      v777704 (∑ g, wt (a (x g)) ≤ σ) := v708981.mono (v074912.w319290 ha σ w513829) (by omega)
lemma w393114 [Nonempty ι] {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, w843220 (a · i))
    (ho : ∀ i, w843220 (o · i)) : w516496 (1000 * (n + w + 1)) fun x => v777704 (∀ j, o x j = v777704 (j.1 < w733006 (a x))) :=
  w550935 (v074912.w281736 ha ho) (by omega)

namespace w379299
variable {Φ Ψ : I → (v188849 T → ι → F) → w654877}
lemma v376620 {Θ : (v188849 T → ι → F) → w654877} (h : w851932 s Θ) : w379299 s 0 fun _ : I => Θ :=
  ⟨Empty, inferInstance, _, 0, by simp, v708981.comp (f := fun x i => x (.inr i)) h fun _ => .v910903 _, fun _ _ => rfl⟩
lemma v807956 {f : (ι → F) → w654877} (h : w516496 s f) : w379299 s 0 fun (_ : I) (x : v188849 T → ι → F) => ∏ g, f (x g) := v376620 (v708981.loc h)
lemma mono (h : w379299 s α Φ) (a : s ≤ s') (b : α ≤ α') (e : ∀ i x, Φ i x = Ψ i x) : w379299 s' α' Ψ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := h
  ⟨D, i, Θ, d, p.trans b, v708981.mono q a, fun i x => (r i x).trans (e i x)⟩
lemma w002935 {I' : Type} (h : w379299 s α Φ) (r : I' → I) : w379299 s α fun i => Φ (r i) :=
  let ⟨D, i, Θ, d, p, q, e⟩ := h
  ⟨D, i, Θ, fun i => d (r i), p, q, fun i => e (r i)⟩
lemma comp (h : w379299 s α Φ) (f : (κ → F) → ι → F) (hf : ∀ i, w843220 (f · i)) :
    w379299 s α fun i x => Φ i fun g => f (x g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, v708981.comp (f := fun x => Sum.elim (fun i => x (.inl i)) (f fun i => x (.inr i))) q
    (by rintro (i | i); exacts [.v910903 _, (hf i).w876644 _]), fun _ _ => by exact r _ _⟩
lemma w876644 (h : w379299 s α Φ) (r : ι → κ) : w379299 s α fun i x => Φ i fun g j => x g (r j) := h.comp _ fun _ => .v910903 _
lemma mul (h : w379299 s α Φ) (h' : w379299 s' α' Ψ) : w379299 (s + s') (α + α') fun i x => Φ i x * Ψ i x :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  let ⟨D', _, _, d', p', q', r'⟩ := h'
  ⟨D ⊕ D', inferInstance, _, fun i g => Sum.elim (d i g) (d' i g), by simp; omega, v708981.mul
    (v708981.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) fun i => x (.inr i)) q
      (by rintro (_ | _) <;> exact .v910903 _))
    (v708981.comp (f := fun x => Sum.elim (fun i => x (.inl (.inr i))) fun i => x (.inr i)) q'
      (by rintro (_ | _) <;> exact .v910903 _)),
    fun i x => by exact congrArg₂ (· * ·) (r i x) (r' i x)⟩
lemma v227210 {J : Type} [Fintype J] {Φ : J → I → (v188849 T → ι → F) → w654877} (h : ∀ j, w379299 s α (Φ j)) :
    w379299 (card J * s) (card J * α) fun i x => ∏ j, Φ j i x := by
  have key : ∀ S : Finset J, w379299 (#S * s) (#S * α) fun i x => ∏ j ∈ S, Φ j i x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact (v807956 (s := 0) w051011).mono (by simp) (by simp) fun _ _ => by simp
    | insert j S hj ih =>
      exact ((h j).mul ih).mono (by rw [card_insert_of_notMem hj]; linarith)
        (by rw [card_insert_of_notMem hj]; linarith) fun _ _ => by rw [prod_insert hj]
  exact key univ
lemma v078602 [Fintype κ] {Φ : I → (v188849 T → ι ⊕ κ → F) → w654877} (h : w379299 s α Φ) :
    w379299 (card κ + s) α fun i x => ∑ b : v188849 T → κ → F, Φ i fun g => Sum.elim (x g) (b g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, v708981.sum (v708981.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) (Sum.elim
    (fun i => x (.inl (.inr i))) fun i => x (.inr i))) q (by rintro (_ | _ | _) <;> exact .v910903 _)),
    fun _ _ => sum_congr rfl fun _ _ => by exact r _ _⟩
lemma w524655 [Fintype κ] {Φ : I → (v188849 T → ι ⊕ κ → F) → w654877} (h : w379299 s α Φ) (c : I → v188849 T → κ → F) :
    w379299 s (α + card κ) fun i x => Φ i fun g => Sum.elim (x g) (c i g) :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  ⟨D ⊕ κ, inferInstance, _, fun i g => Sum.elim (d i g) (c i g), by simpa,
    v708981.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i)))
      (Sum.elim (fun i => x (.inr i)) fun i => x (.inl (.inr i)))) q (by rintro (_ | _ | _) <;> exact .v910903 _),
    fun _ _ => by exact r _ _⟩
omit V in
lemma lift' {V V' : Val} (h : V.Le V') (H : @w379299 V _ _ _ s α Φ) : @w379299 V' _ _ _ s α Φ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := H
  ⟨D, i, Θ, d, p, @w851932.lift' V _ _ _ V V' h Θ q, r⟩
lemma v425603 [Fintype κ] (w744651 : 10 ^ 8 ≤ T) {f : I → (v188849 T × κ → F) → w654877} (h : ∀ i, w646382 (x * 2 ^ T) (f i))
    (h1 : card κ < x) (h2 : x ≤ 2 ^ T) :
    w379299 (x * T ^ 4) (x * T ^ 2) fun i (y : v188849 T → κ → F) => f i fun p => y p.1 p.2 := by
  obtain ⟨D, i, Θ, a, b, c⟩ := w771234 κ T x (T + 2)
    (by have := @Nat.lt_two_pow_self T; rw [pow_add]; omega) (by omega)
  choose d hd using fun i => c (f i) (h i)
  refine ⟨D, i, Θ, d, a.trans ?_, v708981.mono b ?_, hd⟩
  · calc _ ≤ 100 * (2 * x) * (3 * T) := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T), Nat.mul_le_mul_left (x * T) w744651]
  · calc _ ≤ 10 ^ 6 * (2 * x) * (3 * T) ^ 3 := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T ^ 3), Nat.mul_le_mul_left (x * T ^ 3) w744651]
lemma v688623 [Fintype κ] (w744651 : 10 ^ 8 ≤ T) {μ : Type} [Fintype μ] {Φ : I → (v188849 T → ι ⊕ κ → F) → w654877} (H : w379299 s α Φ)
    (r : μ → ι) (G : I → (v188849 T × μ → F) → v188849 T × κ → F) (h : ∀ i, w523590 (x * 2 ^ T) (G i))
    (h1 : card μ + card κ < x) (h2 : x ≤ 2 ^ T) : w379299 (x + (x * T ^ 4 + s)) (x * T ^ 2 + α)
      fun i y => Φ i fun g => Sum.elim (y g) fun k => G i (fun p => y p.1 (r p.2)) (g, k) :=
  (((v425603 w744651 (fun i => @w609473 Val.v509967 _ _ _ _ (h i) (Equiv.prodSumDistrib _ μ κ).symm) (by simpa) h2).w876644
    (Sum.map r id)).mul H).v078602.mono (by omega) le_rfl fun i y =>
    (sum_congr rfl fun b _ => congrArg (· * _) (w279204 (by simp [funext_iff]))).trans
      (w967944 (fun g k => G i (fun p => y p.1 (r p.2)) (g, k)) _)
end w379299

end
end w357961.v810778
