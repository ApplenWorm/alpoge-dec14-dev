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

lemma w523590.on (h : w523590 s a) : w597079 w161820 s a := ⟨_, h, fun _ _ _ => rfl⟩

lemma w597079.le {a' : (ι → F) → κ → F} (h : w597079 w161820 s a) (hs : s ≤ s') (e : ∀ x, w161820 x → a' x = a x) :
    w597079 w161820 s' a' := by
  obtain ⟨Φ, h1, h2⟩ := h
  exact ⟨Φ, w550935 h1 hs, fun x hx b => by rw [h2 x hx, e x hx]⟩

lemma w597079.ext (h : w597079 w161820 s a) {Ψ : (κ ⊕ μ → F) → w654877} (h' : w646382 s' Ψ)
    (e : ∀ x, w161820 x → ∀ b, Ψ (Sum.elim (a x) b) = v777704 (b = g x)) :
    w597079 w161820 (s + s') fun x => Sum.elim (a x) (g x) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, (w609473 h1 (Sum.map id .inl)).mul (w609473 h' .inr), fun x hx b => ?_⟩
  have e1 : (fun i => Sum.elim x b (Sum.map id Sum.inl i)) = Sum.elim x fun k => b (.inl k) := by
    funext i; cases i <;> rfl
  have e2 : (fun i => Sum.elim x b (Sum.inr i)) = Sum.elim (fun k => b (.inl k)) fun k => b (.inr k) := by
    funext i; cases i <;> rfl
  rw [e1, e2, h2 x hx]
  by_cases q : (fun k => b (.inl k)) = a x
  · rw [q, e x hx, w147641 rfl, one_mul]
    exact w279204 (by simp [funext_iff, ← q])
  · rw [w689352 q, zero_mul, w689352 fun o => q (by rw [o]; rfl)]

lemma w597079.w854331 (h : w597079 w161820 s a) {f : (κ → F) → μ → F} (h' : w523590 s' f) (e : ∀ x, w161820 x → g x = f (a x)) :
    w597079 w161820 (s + s') fun x => Sum.elim (a x) (g x) :=
  h.ext h' fun x hx b => by rw [e x hx]; rfl

lemma w597079.proj [Fintype κ] [Fintype μ] (h : w597079 w161820 s a) (r : μ → κ) :
    w597079 w161820 (card κ + (s + card μ)) fun x k => a x (r k) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, w481191 ((w609473 h1 (Sum.map .inl id)).mul (w174327 (f := fun x k => x (.inl (.inr k)))
    (g := fun x k => x (.inr (r k))) (fun _ => .v910903 _) fun _ => .v910903 _)), fun x hx b => ?_⟩
  have e1 : ∀ u : κ → F, (fun i => Sum.elim (Sum.elim x b) u (Sum.map Sum.inl id i)) = Sum.elim x u := fun u => by
    funext i; cases i <;> rfl
  simp only [e1, h2 x hx, w967944, Sum.elim_inl, Sum.elim_inr]

lemma w597079.w497969 {Q D K V Z : Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V] {N q σ : ℕ} (h : w597079 w161820 s a)
    (w433707 : (κ → F) → Q → K → F) (w451517 : (κ → F) → D → K → F) (w985925 : (κ → F) → D → V → F)
    (lq : ∀ j k, w843220 (w433707 · j k)) (ld : ∀ j k, w843220 (w451517 · j k)) (lv : ∀ j k, w843220 (w985925 · j k))
    {key : Z → K → F} (w036682 : key.Injective) (val : (ι → F) → Z → V → F) (w277309 : (ι → F) → Q → Z)
    (w084346 : (ι → F) → D → Z) (e1 : ∀ x, w161820 x → ∀ j, w433707 (a x) j = key (w277309 x j))
    (e2 : ∀ x, w161820 x → ∀ j, w451517 (a x) j = key (w084346 x j) ∧ w985925 (a x) j = val x (w084346 x j))
    (w694113 : ∀ x, w161820 x → ∀ j, ∃ d, w084346 x d = w277309 x j) (h1 : card Q + card D ≤ N) (h2 : N ≤ 2 ^ σ)
    (h3 : card K + card V + 1 ≤ q) (h4 : σ + 1 ≤ q) (h5 : 1000 ≤ q) :
    w597079 w161820 (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Q × V => val x (w277309 x p.1) p.2 := by
  refine h.ext (w550935 (w909573 (κ ⊕ Q × V) (Q ⊕ D) K V σ
    (fun y => Sum.elim (w433707 fun i => y (.inl i)) (w451517 fun i => y (.inl i)))
    (fun y => Sum.elim (fun j k => y (.inr (j, k))) (w985925 fun i => y (.inl i))) (by simpa using h1.trans h2)
    (by rintro (j | j) k; exacts [(lq j k).w876644 _, (ld j k).w876644 _])
    (by rintro (j | j) k; exacts [.v910903 _, (lv j k).w876644 _])) ?_) fun x hx b => w279204 ?_
  · calc _ ≤ q * N * q * q ^ 2 := by rw [Fintype.card_sum]; gcongr
      _ = _ := by ring
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall, e1 x hx, (e2 x hx _).1, (e2 x hx _).2, w036682.eq_iff]
  constructor
  · intro H
    funext ⟨j, k⟩
    obtain ⟨d, hd⟩ := w694113 x hx j
    simpa [hd] using congrFun ((H.1 j).2 d hd.symm) k
  · rintro rfl
    exact ⟨fun j => ⟨fun j' o => by simp [o], fun d o => by simp [o]⟩,
      fun d => ⟨fun j o => by simp [o], fun d' o => by simp [o]⟩⟩

lemma w597079.v388986 [Fintype μ] (h : w597079 w161820 s g) (hG : w523590 s' fun x (_ : Unit) => v777704 (w161820 x)) :
    w523590 (1 + (s' + (10 * s + 10 * card μ))) fun x k => v777704 (w161820 x) * g x k := by
  obtain ⟨Φ, h1, h2⟩ := h
  have z : w646382 (card μ) fun y : (ι ⊕ μ) ⊕ Unit → F => v777704 ((fun k => y (.inl (.inr k))) = 0) :=
    w174327 (fun _ => .v910903 _) fun _ => .const _
  refine w987486 (w550935 (w523590.use (hG.w876644 (R := ι ⊕ μ) .inl)
    (w242364 (.v910903 (.inr ())) (w609473 h1 .inl) z)) (by simp)) fun y => ?_
  have e : (fun i => y i) = Sum.elim (fun i => y (.inl i)) fun k => y (.inr k) := by funext i; cases i <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, w831236]
  by_cases q : w161820 fun i => y (.inl i)
  · rw [ite_eq_left q, e, h2 _ q]; simp [q]
  · rw [ite_eq_right q]; simp [q, Pi.zero_def]

lemma w523590.w270488 {J : Type} [Fintype J] {w : ℕ} (n : ℕ) {act : (ι → F) → J → F} (ha : ∀ j, w843220 (act · j))
    (w513829 : card J < 2 ^ w) : w523590 (20 * (card J + 1) * (w + 1)) fun x (_ : Unit) => v777704 (wt (act x) ≤ n) := by
  have v : ∀ t, w843220 fun x : (ι ⊕ Unit) ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => w843220.v910903 _
  have hc : ∀ (p : J → Prop) t, w733006 (w687516 w (w130284 p t)) = w130284 p t := fun p t => w042790 ((card_le_univ _).trans_lt w513829)
  have hn : w733006 (w687516 w (min n (card J))) = min n (card J) := w042790 ((min_le_right ..).trans_lt w513829)
  have hw : ∀ x, wt (act x) ≤ n ↔ w130284 (act x · = 1) (card J) ≤ min n (card J) := fun x => by
    rw [w419078, le_min_iff, and_iff_left (card_le_univ _), wt]; congr!
  refine w550935 (w243959 (w782360 (w646692 (fun j => (ha j).w876644 fun i => .inl (.inl i)) fun t k => v (t, k))
    (v810778.w285766.w452360 w (fun k => v (.last _, k)) (fun k => w843220.const (w687516 w (min n (card J)) k))
      (w843220.const 1) (w843220.v910903 (.inl (.inr ()))))) (fun x p => w687516 w (w130284 (act (fun i => x (.inl i)) · = 1) p.1) p.2)
    fun x b => ?_) (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, hn, ← le_iff_lt_or_eq, hw, funext_iff (α := Unit),
    Unique.forall_iff, w381184]
  refine ⟨fun h => ⟨funext fun p => congrFun (w323031 ((h.1 p.1).trans (hc _ _).symm)) p.2,
    by rw [h.2, h.1]; rfl⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc _ t, by rw [h]; exact iff_of_eq (congrArg (· ≤ _) (hc _ _).symm)⟩

lemma w523590.v392561 [Fintype ι] {R : Type} [Fintype R] (e : R ↪ ι) {w501155 : R → Option (ℕ × Bool)} {i₀ k w : ℕ} (σ : ℕ)
    (hl : ∀ r j, w501155 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hw : card ι + 2 * k < 2 ^ w) :
    w523590 (50 * (card ι + 2 * k + 1) * (w + 1)) fun x (_ : Unit) =>
      v777704 ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ v900361.w767388 σ w501155 fun r => x (e r)) := by
  have hR := Fintype.card_le_of_embedding e
  let w664428 := fun j : Fin k × Bool => {r // w501155 r = some (i₀ + j.1, j.2)}
  have hF : ∑ j, card (w664428 j) ≤ card R := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
    rintro ⟨⟨j, b⟩, r, h⟩ ⟨⟨j', b'⟩, r', h'⟩ (rfl : r = r')
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans h'))
    obtain rfl : j = j' := Fin.ext (Nat.add_left_cancel h1)
    rfl
  have h1 : w523590 (∑ j, 20 * (card (w664428 j) + 1) * (w + 1)) fun (x : ι → F) (j : Fin k × Bool) =>
      v777704 (wt (fun r : w664428 j => x (e r)) ≤ σ) :=
    w987486 (w516496.w453232 fun j => w609473 (w523590.w270488 (w := w) σ (act := fun x (r : w664428 j) => x (e r)) (fun _ => .v910903 _)
      (by have := Fintype.card_subtype_le fun r => w501155 r = some (i₀ + j.1, j.2); simp only [w664428]; omega))
      (Sum.map id fun _ => j)) fun x => by simp [w781523, funext_iff]
  have h2 := w523590.w270488 (ι := ι ⊕ Fin k × Bool) (w := w) 0 (J := ι ⊕ Fin k × Bool)
    (act := fun y => Sum.elim (fun p => if ∃ r, e r = p then 0 else y (.inl p)) fun j => y (.inr j) + 1)
    (by rintro (p | j); exacts [(w843220.v910903 _).map fun a => if ∃ r, e r = p then 0 else a, (w843220.v910903 _).map (· + 1)])
    (by simp; omega)
  refine w987486 (w550935 (w523590.use (h1.w876644 (R := ι ⊕ Unit) .inl)
    (w609473 h2 (Sum.elim (Sum.map .inl id) fun u => .inl (.inr u)))) ?_) fun y => w279204 ?_
  · rw [← sum_mul, ← mul_sum, sum_add_distrib]
    have := Nat.mul_le_mul_right (w + 1) (hF.trans hR)
    simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      smul_eq_mul]
    nlinarith [Nat.zero_le (k * w), Nat.zero_le (card ι * w)]
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id]
  refine iff_of_eq (congrArg _ (funext fun _ => w279204 ?_))
  obtain ⟨x, hx⟩ : ∃ x : ι → F, ∀ i, y (.inl i) = x i := ⟨_, fun _ => rfl⟩
  simp only [hx]
  have c : ∀ j : Fin k × Bool, wt (fun r : w664428 j => x (e r)) = w361913 w501155 (fun r => x (e r)) (i₀ + j.1, j.2) := fun j => by
    unfold wt w361913
    refine card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext) fun r h => ?_
    have h := (mem_filter.1 h).2
    exact ⟨⟨r, h.1⟩, by simpa using h.2, rfl⟩
  have w747348 : ∀ a : F, ¬ a = 1 ↔ a = 0 := by decide
  have w583709 : ∀ p : Prop, (v777704 p : F) + 1 = 0 ↔ p := fun p => by by_cases p <;> simp [*]; decide
  simp only [c]
  simp only [wt, Nat.le_zero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, w747348, w583709, ite_eq_left_iff]
  refine and_congr Iff.rfl ⟨fun h j => h _, fun h j => ?_⟩
  by_cases q : i₀ ≤ j.1 ∧ j.1 < i₀ + k
  · simpa [Nat.add_sub_cancel' q.1] using h (⟨j.1 - i₀, by omega⟩, j.2)
  · rw [w361913, filter_eq_empty_iff.2 fun r _ o => q (hl r j o.1)]; simp

end
end w357961.v810778
