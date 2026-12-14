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
  rcases f with f | c <;> simp only [w107230.ev, Sum.elim_inl, Sum.elim_inr]
  · exact (w849728.coe _).w847700.trans one_le_two
  · split_ifs
    exacts [w496053 ((hV c.1).2.2 _), by norm_num]
lemma w107230.f670928 (f : w107230) (hV : V.v364617 D lo hi) (v) : w988864 lo hi (f.ev v) := by
  rcases f with f | c <;> simp only [w107230.ev, Sum.elim_inl, Sum.elim_inr]
  · exact (w849728.coe _).f670928
  · split_ifs
    exacts [w468855 _ (hV c.1).1 (hV c.1).2.1, w849728.v122109.f670928]

lemma w516496.w847700 {Φ : (ι → F) → w654877} (h : w516496 s Φ) (hV : V.v364617 D lo hi) (x) :
    w225675 D (Φ x) ≤ 2 ^ (2 * s) := by
  obtain ⟨A, C, _, _, arg, rel, hA, hC, e⟩ := h
  rw [e]
  calc _ ≤ ∑ _a : A → F, ∏ _c : C, (2 : ℝ) := (w645316 _ _).trans <| sum_le_sum fun a _ =>
        (w493967 _ _).trans <|
          prod_le_prod₀ (fun c _ => w603083 _ _) fun c _ => (rel c).w847700 hV _
    _ = 2 ^ (card A + card C) := by simp [Fintype.card_fun, ZMod.card, pow_add]
    _ ≤ 2 ^ (2 * s) := pow_le_pow_right₀ one_le_two (by omega)
lemma w516496.f670928 {Φ : (ι → F) → w654877} (h : w516496 s Φ) (hV : V.v364617 D lo hi) (x) : w988864 lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, e⟩ := h
  rw [e]
  exact w988864.v078602 fun a _ => w988864.v227210 fun c _ => (rel c).f670928 hV _
omit V in
lemma Val.w081284 : Val.v509967.v364617 D lo hi :=
  fun t => t.elim

lemma w846913 [Nonempty ι] {J : Type} [Fintype J] {w : ℕ} {a : (ι → F) → J → F}
    {o : (ι → F) → Fin w → F}
    (ha : ∀ j, w843220 (a · j)) (ho : ∀ i, w843220 (o · i)) :
    w516496 (1000 * (card J + w + 1)) fun x => v777704 (w733006 (o x) = wt (a x)) :=
  w550935 (v074912.v655071 ha ho) (by omega)
lemma w686888 [Nonempty ι] {J : Type} [Fintype J] {v w : ℕ} {a : (ι → F) → J → Fin v → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, w843220 (a · j i)) (ho : ∀ i, w843220 (o · i)) :
    w516496 (1000 * (card J * (v + 1) + w + 1)) fun x => v777704 (w733006 (o x) = ∑ j, w733006 (a x j)) :=
  w550935 (v074912.w941198 ha ho) (by generalize card J * (v + 1) = m; omega)
lemma w524934 {J : Type} [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, w843220 (a · j)) (σ : ℕ)
    (w513829 : card J ≤ 2 ^ T) : w851932 (10 ^ 5 * (card J + (T + 1) ^ 2)) fun x : v188849 T → ι → F =>
      v777704 (∑ g, wt (a (x g)) ≤ σ) :=
  w322627 (v074912.w319290 ha σ w513829) (by generalize card J + (T + 1) ^ 2 = m; omega) fun _ => rfl
lemma w393114 [Nonempty ι] {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F}
    (ha : ∀ i, w843220 (a · i)) (ho : ∀ i, w843220 (o · i)) :
    w516496 (1000 * (n + w + 1)) fun x => v777704 (∀ j, o x j = v777704 (j.1 < w733006 (a x))) :=
  w550935 (v074912.w281736 ha ho) (by omega)

namespace w379299
variable {Φ Ψ : I → (v188849 T → ι → F) → w654877}
lemma v376620 {Θ : (v188849 T → ι → F) → w654877} (h : w851932 s Θ) : w379299 s 0 fun _ : I => Θ :=
  ⟨Empty, inferInstance, _, fun _ _ => Empty.elim, by simp,
    w673907 (f := (· ∘ Sum.inr)) h fun i => w843220.v910903 (Sum.inr i), fun _ _ => rfl⟩
lemma v807956 {f : (ι → F) → w654877} (h : w516496 s f) :
    w379299 s 0 fun (_ : I) (x : v188849 T → ι → F) => ∏ g, f (x g) :=
  v376620 (w322627 (w599661 (w609473 h fun i => ((0 : v188849 T), i))) le_rfl fun x => by simp)
lemma mono (h : w379299 s α Φ) (a : s ≤ s') (b : α ≤ α') (e : ∀ i x, Φ i x = Ψ i x) : w379299 s' α' Ψ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  exact ⟨D, _, Θ, d, hD.trans b, w322627 hΘ a fun _ => rfl, fun i x => Eq.trans (r i x) (e i x)⟩
lemma w002935 {I' : Type} (h : w379299 s α Φ) (r : I' → I) : w379299 s α fun i => Φ (r i) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, e⟩ := h
  exact ⟨D, _, Θ, fun i => d (r i), hD, hΘ, fun i => e (r i)⟩
lemma comp (h : w379299 s α Φ) (f : (κ → F) → ι → F) (hf : ∀ i, w843220 (f · i)) :
    w379299 s α fun i x => Φ i fun g => f (x g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D, _, _, d, hD, w673907 (f := fun z => Sum.elim (z ∘ Sum.inl) (f (z ∘ Sum.inr))) hΘ ?_,
    fun i x => r _ _⟩
  rintro (c | i)
  exacts [w843220.v910903 (Sum.inl c), (hf i).w876644 Sum.inr]
lemma w876644 (h : w379299 s α Φ) (r : ι → κ) : w379299 s α fun i x => Φ i fun g j => x g (r j) :=
  h.comp (fun z j => z (r j)) fun j => w843220.v910903 (r j)
lemma mul (h : w379299 s α Φ) (h' : w379299 s' α' Ψ) : w379299 (s + s') (α + α') fun i x => Φ i x * Ψ i x := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  obtain ⟨D', _, w223361, d', hD', w755122, r'⟩ := h'
  refine ⟨D ⊕ D', _, _, fun i g => Sum.elim (d i g) (d' i g), by rw [Fintype.card_sum]; omega,
    w203413 (w673907 (f := fun z => Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr)) hΘ ?_)
      (w673907 (f := fun z => Sum.elim (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr)) w755122 ?_),
    fun i x => congrArg₂ (· * ·) (r i x) (r' i x)⟩
  all_goals rintro (c | j) <;> exact w843220.v910903 _
lemma v227210 {J : Type} [Fintype J] {Φ : J → I → (v188849 T → ι → F) → w654877} (h : ∀ j, w379299 s α (Φ j)) :
    w379299 (card J * s) (card J * α) fun i x => ∏ j, Φ j i x := by
  have key (S : Finset J) : w379299 (#S * s) (#S * α) fun i x => ∏ j ∈ S, Φ j i x := by
    induction S using Finset.induction_on with
    | empty => exact (v807956 (w051011 (s := 0))).mono (by simp) (by simp) fun _ _ => by simp
    | @insert a S ha ih =>
      exact ((h a).mul ih).mono (by simp [ha, add_mul, add_comm]) (by simp [ha, add_mul, add_comm])
        fun i x => (prod_insert (f := (Φ · i x)) ha).symm
  simpa using key univ
lemma v078602 [Fintype κ] {Φ : I → (v188849 T → ι ⊕ κ → F) → w654877} (h : w379299 s α Φ) :
    w379299 (card κ + s) α fun i x => ∑ b : v188849 T → κ → F, Φ i fun g => Sum.elim (x g) (b g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D, _, _, d, hD, w256543 (w673907 (f := fun z =>
    Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (Sum.elim (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr))) hΘ ?_),
    fun i x => sum_congr rfl fun b _ => r i _⟩
  rintro (c | i | k) <;> exact w843220.v910903 _
lemma w524655 [Fintype κ] {Φ : I → (v188849 T → ι ⊕ κ → F) → w654877} (h : w379299 s α Φ) (c : I → v188849 T → κ → F) :
    w379299 s (α + card κ) fun i x => Φ i fun g => Sum.elim (x g) (c i g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D ⊕ κ, _, _, fun i g => Sum.elim (d i g) (c i g), by rw [Fintype.card_sum]; omega,
    w673907 (f := fun z =>
      Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) (z ∘ Sum.inl ∘ Sum.inr))) hΘ ?_,
    fun i x => r i _⟩
  rintro (a | i | k) <;> exact w843220.v910903 _
omit V in
lemma lift' {V V' : Val} (h : V.Le V') (H : @w379299 V _ _ _ s α Φ) : @w379299 V' _ _ _ s α Φ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := H
  exact ⟨D, _, Θ, d, hD, w851932.lift' h hΘ, r⟩
lemma v425603 [Fintype κ] (w744651 : 10 ^ 8 ≤ T) {f : I → (v188849 T × κ → F) → w654877}
    (h : ∀ i, w646382 (x * 2 ^ T) (f i))
    (h1 : card κ < x) (h2 : x ≤ 2 ^ T) :
    w379299 (x * T ^ 4) (x * T ^ 2) fun i (y : v188849 T → κ → F) => f i fun p => y p.1 p.2 := by
  have T1 : 100000000 ≤ T := by simpa using w744651
  have := T.lt_two_pow_self
  obtain ⟨D, _, Θ, hD, hΘ, hU⟩ :=
    w771234 κ T x (T + 2) (by rw [pow_succ, pow_succ]; omega) (by omega)
  choose d hd using fun i => hU (f i) (h i)
  refine ⟨D, _, Θ, d, hD.trans ?_, w322627 hΘ ?_ fun _ => rfl, hd⟩
  · calc _ ≤ 100 * (2 * x) * (3 * T) := by gcongr <;> omega
      _ ≤ x * T ^ 2 := by nlinarith [Nat.mul_le_mul_left (x * T) (show 600 ≤ T by omega)]
  · calc _ ≤ 10 ^ 6 * (2 * x) * (3 * T) ^ 3 := by gcongr <;> omega
      _ ≤ x * T ^ 4 := by nlinarith [Nat.mul_le_mul_left (x * T ^ 3) (show 54000000 ≤ T by omega)]
lemma v688623 [Fintype κ] (w744651 : 10 ^ 8 ≤ T) {μ : Type} [Fintype μ]
    {Φ : I → (v188849 T → ι ⊕ κ → F) → w654877} (H : w379299 s α Φ)
    (r : μ → ι) (G : I → (v188849 T × μ → F) → v188849 T × κ → F) (h : ∀ i, w523590 (x * 2 ^ T) (G i))
    (h1 : card μ + card κ < x) (h2 : x ≤ 2 ^ T) : w379299 (x + (x * T ^ 4 + s)) (x * T ^ 2 + α)
      fun i y => Φ i fun g => Sum.elim (y g) fun k => G i (fun p => y p.1 (r p.2)) (g, k) := by
  have hp := v425603 (κ := μ ⊕ κ) w744651
    (fun i => w609473 (V₀ := Val.v509967) (h i) (Equiv.prodSumDistrib _ _ _).symm)
    (by simpa using h1) h2
  refine (((hp.w876644 (Sum.map r id)).mul H).v078602).mono (Nat.add_le_add_right (by omega) _) le_rfl
    fun i y => (sum_congr rfl fun b _ => ?_).trans (w967944
      (fun g k => G i (fun p => y p.1 (r p.2)) (g, k)) fun b => Φ i fun g => Sum.elim (y g) (b g))
  try dsimp only
  congr 1
  exact w279204 ⟨fun e => by ext g k; exact congrFun e (g, k), by rintro rfl; rfl⟩
end w379299

end
end w357961.v810778
