module
public import P.M32581
public import P.M57404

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

def w597079 {ι κ : Type} (w161820 : (ι → F) → Prop) (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  ∃ Φ : (ι ⊕ κ → F) → w654877, w646382 s Φ ∧ ∀ x, w161820 x → ∀ b, Φ (Sum.elim x b) = v777704 (b = g x)

variable {ι κ μ : Type} {w161820 : (ι → F) → Prop} {s s' : ℕ} {a : (ι → F) → κ → F} {g : (ι → F) → μ → F}

lemma w523590.on (h : w523590 s a) : w597079 w161820 s a := by
  exact ⟨_, h, fun _ _ _ => rfl⟩

lemma w597079.le {a' : (ι → F) → κ → F} (h : w597079 w161820 s a) (hs : s ≤ s') (e : ∀ x, w161820 x → a' x = a x) :
    w597079 w161820 s' a' := by
  obtain ⟨Φ, hΦ, he⟩ := h
  exact ⟨Φ, w550935 hΦ hs, fun x hx b => by rw [he x hx, e x hx]⟩

lemma w597079.ext (h : w597079 w161820 s a) {Ψ : (κ ⊕ μ → F) → w654877} (h' : w646382 s' Ψ)
    (e : ∀ x, w161820 x → ∀ b, Ψ (Sum.elim (a x) b) = v777704 (b = g x)) :
    w597079 w161820 (s + s') fun x => Sum.elim (a x) (g x) := by
  obtain ⟨Φ, hΦ, he⟩ := h
  refine ⟨fun y => Φ (fun i => y (Sum.map id Sum.inl i)) * Ψ (fun j => y (.inr j)),
    w516496.mul (w609473 hΦ _) (w609473 h' _), fun x hx c => ?_⟩
  have h1 : (fun i => Sum.elim x c (Sum.map id Sum.inl i)) = Sum.elim x fun k => c (.inl k) := by
    funext i; cases i <;> rfl
  have hc : c = Sum.elim (fun k => c (.inl k)) fun m => c (.inr m) := (Sum.elim_comp_inl_inr c).symm
  simp only [h1, he x hx]
  by_cases h2 : (fun k => c (.inl k)) = a x
  · rw [w147641 h2, one_mul]
    conv_lhs => rw [show (fun j => Sum.elim x c (Sum.inr j)) = c from rfl, hc, h2, e x hx]
    conv_rhs => rw [hc, h2]
    exact w279204 ⟨fun h => by rw [h], fun h => funext fun m => congrFun h (.inr m)⟩
  · rw [w689352 h2, zero_mul, w689352]
    rintro rfl; exact h2 rfl

lemma w597079.w854331 (h : w597079 w161820 s a) {f : (κ → F) → μ → F} (h' : w523590 s' f) (e : ∀ x, w161820 x → g x = f (a x)) :
    w597079 w161820 (s + s') fun x => Sum.elim (a x) (g x) := by
  exact h.ext h' fun x hx b => by rw [e x hx]; rfl

lemma w597079.proj [Fintype κ] [Fintype μ] (h : w597079 w161820 s a) (r : μ → κ) :
    w597079 w161820 (card κ + (s + card μ)) fun x k => a x (r k) := by
  obtain ⟨Φ, hΦ, he⟩ := h
  have H := w481191 (B := κ) (w516496.mul (w609473 hΦ (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr))
    (w174327 (K := μ) (f := fun z k => z (.inl (.inr k))) (g := fun z k => z (.inr (r k)))
      (fun _ => w843220.v910903 _) (fun _ => w843220.v910903 _)))
  refine ⟨_, H, fun x hx c => ?_⟩
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (w967944 (a x) fun b => (v777704 (c = fun k => b (r k)) : w654877))
  have h1 : (fun i => Sum.elim (Sum.elim x c) b (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr i)) =
      Sum.elim x b := by funext i; cases i <;> rfl
  simp only [h1, he x hx b]; rfl

lemma w597079.w497969 {Q D K V Z : Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V] {N q σ : ℕ} (h : w597079 w161820 s a)
    (w433707 : (κ → F) → Q → K → F) (w451517 : (κ → F) → D → K → F) (w985925 : (κ → F) → D → V → F)
    (lq : ∀ j k, w843220 (w433707 · j k)) (ld : ∀ j k, w843220 (w451517 · j k)) (lv : ∀ j k, w843220 (w985925 · j k))
    {key : Z → K → F} (w036682 : key.Injective) (val : (ι → F) → Z → V → F) (w277309 : (ι → F) → Q → Z)
    (w084346 : (ι → F) → D → Z) (e1 : ∀ x, w161820 x → ∀ j, w433707 (a x) j = key (w277309 x j))
    (e2 : ∀ x, w161820 x → ∀ j, w451517 (a x) j = key (w084346 x j) ∧ w985925 (a x) j = val x (w084346 x j))
    (w694113 : ∀ x, w161820 x → ∀ j, ∃ d, w084346 x d = w277309 x j) (h1 : card Q + card D ≤ N) (h2 : N ≤ 2 ^ σ)
    (h3 : card K + card V + 1 ≤ q) (h4 : σ + 1 ≤ q) (h5 : 1000 ≤ q) :
    w597079 w161820 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Q × V => val x (w277309 x p.1) p.2 := by
  classical
  refine h.ext (Ψ := fun y => v777704 (∀ j j' : Q ⊕ D,
      Sum.elim (w433707 fun i => y (.inl i)) (w451517 fun i => y (.inl i)) j =
        Sum.elim (w433707 fun i => y (.inl i)) (w451517 fun i => y (.inl i)) j' →
      Sum.elim (fun (w403562 : Q) v => y (.inr (w403562, v))) (w985925 fun i => y (.inl i)) j =
        Sum.elim (fun (w403562 : Q) v => y (.inr (w403562, v))) (w985925 fun i => y (.inl i)) j')) ?_ ?_
  · refine w550935 (w909573 _ (Q ⊕ D) K V σ _ _ (by rw [Fintype.card_sum]; omega) ?_ ?_) ?_
    · rintro (j | j) k
      · exact (lq j k).w876644 _
      · exact (ld j k).w876644 _
    · rintro (j | j) k
      · exact w843220.v910903 _
      · exact (lv j k).w876644 _
    · rw [Fintype.card_sum]
      calc 1000 * (card Q + card D) * (card K + card V + 1) * (σ + 1) ^ 2
          ≤ q * N * q * q ^ 2 := by gcongr
        _ = N * q ^ 4 := by ring
  · intro x hx b
    have hz : ∀ j : Q ⊕ D, Sum.elim (w433707 (a x)) (w451517 (a x)) j = key (Sum.elim (w277309 x) (w084346 x) j) := by
      rintro (j | j)
      · exact e1 x hx j
      · exact (e2 x hx j).1
    apply w279204
    simp only [Sum.elim_inl, Sum.elim_inr, hz, w036682.eq_iff]
    constructor
    · intro H
      funext ⟨j, v⟩
      obtain ⟨d, hd⟩ := w694113 x hx j
      have := congrFun (H (.inl j) (.inr d) (by simp [hd])) v
      simp only [Sum.elim_inl, Sum.elim_inr, (e2 x hx d).2] at this
      rw [this, hd]
    · rintro rfl (j | j) (j' | j') w610183 <;>
        simp only [Sum.elim_inl, Sum.elim_inr, (e2 x hx _).2] at w610183 ⊢ <;> rw [w610183]

lemma w597079.v388986 [Fintype μ] (h : w597079 w161820 s g) (hG : w523590 s' fun x (_ : Unit) => v777704 (w161820 x)) :
    w523590 (1 + (s' + (10 * s + 10 * card μ))) fun x k => v777704 (w161820 x) * g x k := by
  obtain ⟨Φ, hΦ, he⟩ := h
  have H := w523590.use (hG.w876644 (Sum.inl : ι → ι ⊕ μ))
    (w242364 (b := fun z : (ι ⊕ μ) ⊕ Unit → F => z (.inr ())) (w843220.v910903 _) (w609473 hΦ Sum.inl)
      (w174327 (K := μ) (f := fun z k => z (.inl (.inr k))) (g := fun _ _ => 0) (fun _ => w843220.v910903 _)
        (fun _ => w843220.const _)))
  refine w987486 (w550935 H (by simp)) fun y => ?_
  have hy : y = Sum.elim (fun i => y (.inl i)) fun k => y (.inr k) := (Sum.elim_comp_inl_inr y).symm
  by_cases hg : w161820 fun i => y (.inl i)
  · simp only [Sum.elim_inr, Sum.elim_inl, w147641 hg, ↓reduceIte, one_mul]
    conv_rhs => rw [hy]
    rw [he _ hg]
  · simp only [Sum.elim_inr, Sum.elim_inl, w689352 hg, zero_mul]
    rfl

lemma w523590.w270488 {J : Type} [Fintype J] {w : ℕ} (n : ℕ) {act : (ι → F) → J → F} (ha : ∀ j, w843220 (act · j))
    (w513829 : card J < 2 ^ w) : w523590 (20 * (card J + 1) * (w + 1)) fun x (_ : Unit) => v777704 (wt (act x) ≤ n) := by
  have hct : ∀ x t, w130284 (act x · = 1) t < 2 ^ w := fun x t =>
    (Finset.card_le_univ _).trans_lt (by simpa using w513829)
  have hwt : ∀ x, wt (act x) ≤ card J := fun x => (Finset.card_le_univ _).trans (by simp)
  have H := w243959 (B := Fin (card J + 1) × Fin w)
    (p := fun z : (ι ⊕ Unit) ⊕ (Fin (card J + 1) × Fin w) → F => (∀ t, w733006 (fun i => z (.inr (t, i))) = w130284 (act (fun i => z (.inl (.inl i))) · = 1) t) ∧
      (z (.inl (.inr ())) = 1 ↔ w733006 (fun i => z (.inr (Fin.last _, i))) < w733006 (w687516 w (min n (card J))) ∨
        w733006 (fun i => z (.inr (Fin.last _, i))) = w733006 (w687516 w (min n (card J))) ∧ (1 : F) = 1))
    (w782360 (w646692 (fun j => (ha j).w876644 _) fun _ _ => w843220.v910903 _)
      (w285766.w452360 w (fun _ => w843220.v910903 _) (fun _ => w843220.const _) (w843220.const _) (w843220.v910903 _)))
    (fun (y : ι ⊕ Unit → F) w109547 => w687516 w (w130284 (act (fun i => y (.inl i)) · = 1) w109547.1) w109547.2)
    (q := fun y : ι ⊕ Unit → F => (fun k => y (.inr k)) = fun _ => v777704 (wt (act fun i => y (.inl i)) ≤ n)) ?_
  · refine w550935 H ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  · intro y b
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hb : (∀ t, w733006 (fun i => b (t, i)) = w130284 (act (fun i => y (.inl i)) · = 1) t) ↔
        b = fun w109547 => w687516 w (w130284 (act (fun i => y (.inl i)) · = 1) w109547.1) w109547.2 := by
      constructor
      · intro H; funext ⟨t, i⟩; rw [← w348184 (H t)]
      · rintro rfl t; exact w042790 (hct (fun i => y (.inl i)) t)
    rw [← hb]
    refine and_congr_right fun H => ?_
    have hl : w733006 (fun i => b (Fin.last _, i)) = wt (act fun i => y (.inl i)) := by
      rw [H, Fin.val_last, w419078]; unfold wt; convert rfl
    have key : wt (act fun i => y (.inl i)) < min n (card J) ∨ wt (act fun i => y (.inl i)) = min n (card J) ↔
        wt (act fun i => y (.inl i)) ≤ n := by have := hwt (fun i => y (.inl i)); omega
    simp only [hl, w042790 ((min_le_right _ _).trans_lt w513829), and_true, key]
    constructor
    · intro h2; funext u; cases u
      by_cases hp : wt (act fun i => y (.inl i)) ≤ n
      · rw [w147641 hp]; exact h2.mpr hp
      · rw [w689352 hp]
        rcases w506225 (y (.inr ())) with h0 | h0
        · exact h0
        · exact absurd (h2.mp h0) hp
    · intro h2
      rw [show y (.inr ()) = _ from congrFun h2 (), w831236]

lemma w523590.v392561 [Fintype ι] {R : Type} [Fintype R] (e : R ↪ ι) {w501155 : R → Option (ℕ × Bool)} {i₀ k w : ℕ} (σ : ℕ)
    (hl : ∀ r j, w501155 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hw : card ι + 2 * k < 2 ^ w) :
    w523590 (50 * (card ι + 2 * k + 1) * (w + 1)) fun x (_ : Unit) =>
      v777704 ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ v900361.w767388 σ w501155 fun r => x (e r)) := by
  classical
  let w664428 : Fin k × Bool → Type := fun w555825 => {r : R // w501155 r = some (i₀ + w555825.1, w555825.2)}
  have hR : ∑ w555825, card (w664428 w555825) ≤ card R := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
    rintro ⟨⟨j, b⟩, r, hr⟩ ⟨⟨j', b'⟩, r', hr'⟩ (h : r = r')
    subst h
    rw [hr] at hr'
    simp only [Option.some.injEq, Prod.mk.injEq, Nat.add_left_cancel_iff] at hr'
    obtain ⟨h1, rfl⟩ := hr'
    obtain rfl : j = j' := Fin.ext h1
    rfl
  have w207522 : card R ≤ card ι := Fintype.card_le_of_embedding e
  have h1 : w523590 (∑ w555825, 20 * (card (w664428 w555825) + 1) * (w + 1))
      fun x (w555825 : Fin k × Bool) => v777704 (wt (fun r : w664428 w555825 => x (e r.1)) ≤ σ) := by
    refine w987486 (w516496.w453232 fun w555825 => w609473 (w523590.w270488 (J := w664428 w555825) σ (act := fun x r => x (e r.1))
      (fun _ => w843220.v910903 _) ((Fintype.card_subtype_le _).trans_lt (by omega)))
        (Sum.elim Sum.inl fun _ => Sum.inr w555825)) fun y => ?_
    rw [w781523]
    exact w279204 ⟨fun h w555825 => funext fun _ => congrFun h w555825, fun h => funext fun w555825 => congrFun (h w555825) ()⟩
  let act' : (ι ⊕ (Fin k × Bool) → F) → ι ⊕ (Fin k × Bool) → F := fun z =>
    Sum.elim (fun p => if ∃ r, e r = p then 0 else z (.inl p)) fun w555825 => 1 + z (.inr w555825)
  have h2 := w523590.w270488 0 (act := act') (w := w) (by
      rintro (p | w555825)
      · exact (w843220.v910903 (Sum.inl p)).map fun v => if ∃ r, e r = p then 0 else v
      · exact (w843220.v910903 (Sum.inr w555825)).map (1 + ·))
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega)
  have H := w523590.use (h1.w876644 (Sum.inl : ι → ι ⊕ Unit)) (w609473 h2
    (Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr) fun _ => Sum.inl (Sum.inr ())))
  have w810971 : ∀ (κ : R → F) (w555825 : Fin k × Bool),
      w361913 w501155 κ (i₀ + w555825.1, w555825.2) = wt (fun r : w664428 w555825 => κ r.1) := by
    intro κ w555825
    unfold w361913 wt
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1; ext r; simp [and_comm]
  have w169137 : ∀ {J : Type} [Fintype J] (a : J → F), wt a ≤ 0 ↔ ∀ j, a j ≠ 1 := by
    intro J _ a; unfold wt; simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  have w254759 : ∀ P : Prop, ¬ (1 + (v777704 P : F) = 1) ↔ P := by
    intro P; by_cases hP : P
    · rw [w147641 hP]; simp only [hP, iff_true]; decide
    · rw [w689352 hP]; simp only [hP, iff_false, not_not]; decide
  have key : ∀ x : ι → F, wt (act' (Sum.elim x fun w555825 => v777704 (wt (fun r : w664428 w555825 => x (e r.1)) ≤ σ))) ≤ 0 ↔
      ((∀ p, (¬∃ r, e r = p) → x p = 0) ∧ v900361.w767388 σ w501155 fun r => x (e r)) := by
    intro x
    rw [w169137, Sum.forall]
    simp only [act', Sum.elim_inl, Sum.elim_inr, w254759]
    refine and_congr (forall_congr' fun p => ?_) ?_
    · by_cases hp : ∃ r, e r = p
      · simp [hp]
      · rcases w506225 (x p) with h | h <;> simp [hp, h]
    · unfold v900361.w767388
      constructor
      · rintro H ⟨m, b⟩
        by_cases hm : i₀ ≤ m ∧ m < i₀ + k
        · obtain ⟨j, rfl⟩ : ∃ j, m = i₀ + j := ⟨m - i₀, by omega⟩
          exact (w810971 (fun r => x (e r)) (⟨j, by omega⟩, b)).trans_le (H _)
        · refine le_of_eq_of_le ?_ (Nat.zero_le σ)
          unfold w361913; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro r - ⟨hr, -⟩; exact hm (hl r _ hr)
      · intro H w555825; exact (w810971 (fun r => x (e r)) w555825).symm.trans_le (H _)
  refine w987486 (w550935 H ?_) fun y => ?_
  · have hs : ∑ w555825, 20 * (card (w664428 w555825) + 1) * (w + 1) = 20 * (∑ w555825, card (w664428 w555825) + 2 * k) * (w + 1) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]; ring
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hs]
    nlinarith [Nat.mul_le_mul_right (w + 1) (hR.trans w207522), Nat.le_mul_of_pos_right k (Nat.succ_pos w)]
  · apply w279204
    simp only [funext_iff, forall_const, Sum.elim_inr, Sum.elim_inl]
    have hz : (fun i => Sum.elim y (fun w555825 => v777704 ((wt fun r : w664428 w555825 => y (Sum.inl (e r.1))) ≤ σ))
        (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr i)) =
        Sum.elim (fun i => y (.inl i)) fun w555825 => v777704 ((wt fun r : w664428 w555825 => y (Sum.inl (e r.1))) ≤ σ) := by
      funext i; cases i <;> rfl
    rw [hz, w279204 (key _)]
    exact ⟨fun h => h (), fun h _ => h⟩

end
end w357961.v810778
