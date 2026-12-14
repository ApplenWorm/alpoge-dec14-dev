import P.M89658
import P.M40766
import P.M77512
import P.M60024

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803
open w439130.E (v936915 w931289 w153885)
open w439130.G (w036615 w536022)

private theorem w469701 {β : Type} [Fintype β] {V : β → v936915} {w : β → ℝ} {I : Finset v642603}
    (h : w153885 V w I) : w931289 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, w883264])⟩

private theorem w257927 {A : v166225} {n : ℕ} {K : v479324 A n} (hK : K.w306008) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.w922789 ≤ z α) (l : σ × K.C) : K.w922789 ≤ K.v687841 z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ v252340 K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.w846178.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)

theorem w885131 : w028047 := by
  intro w850199 w898679 w745768 w427422 A n ι _ _ K dep τ w592180 w353262
  obtain ⟨w007733, -, -, -, -, -, -, w101481, w087863, -⟩ := w439130.E.w730737
  have w727006 := w850199 K dep τ w592180.num w353262
  obtain ⟨w496742, I₁, -, w106164⟩ := w101481 (∅ : Finset v642603) (K.v687841 (v115716 K dep ∘ Sum.inl))
  obtain ⟨w694143, I₂, hdisj, w805796⟩ := w101481 I₁ (K.v687841 (v115716 K dep ∘ Sum.inr))
  have w146002 := w087863 w496742 (K.v687841 (v115716 K dep ∘ Sum.inl)) 0 0 w694143 (fun _ _ => 0)
    (K.v687841 (v115716 K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ w805796 hdisj (by intro b x y h; rfl) w106164.1
    (w469701 w106164) (fun _ => le_rfl) (by simp [w357961.w080701.v780494])
  set Z : w529675 K dep × K.C → v936915 := Sum.elim w496742 w694143 ∘ Equiv.sumProdDistrib _ _ _ with w512847
  have w651147 : w931289 Z (K.v687841 (v115716 K dep)) 0 := by
    have := w007733 _ _ _ w146002 (Equiv.sumProdDistrib (w001217 K dep) (w536022 dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [w512847]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have w923137 : w931289 (Z ∘ Prod.map Sum.inl id) (K.v687841 (v115716 K dep ∘ Sum.inl)) 0 :=
    w007733 _ _ _ w651147 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have w040040 : w931289 (Z ∘ Prod.map (v929462 K dep τ) id) (K.v687841 (v115716 K dep ∘ v929462 K dep τ)) 0 :=
    w007733 _ _ _ w651147 ⟨Prod.map (v929462 K dep τ) id, w727006.w999859.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := w898679 K w592180 (Z ∘ Prod.map Sum.inl id) (v115716 K dep ∘ Sum.inl) (w959806 K dep τ)
    w923137 (fun x => (w727006.size (.inl x)).1) w727006.card.2.1 w727006.sum.1
  obtain ⟨yp, w181829, hyp, -⟩ := w898679 K w592180 Z (v115716 K dep) (w656684 K dep τ) w651147
    (fun x => (w727006.size x).1) w727006.card.1 w727006.sum.2.1
  have w384333 : ∀ α : w536022 dep, K.v074912 (v190655.int α) ((v115716 K dep ∘ v929462 K dep τ) α) := fun α => by
    rw [← w727006.kind.2 α]
    exact (w727006.size _).1
  choose Θ hΘ using fun ω => w898679 K w592180 (Z ∘ Prod.map (v929462 K dep τ) id) (v115716 K dep ∘ v929462 K dep τ)
    (w456816 K dep τ ω) w040040 w384333 w727006.card.2.2 (w727006.sum.2.2 ω)
  have ha0 : ∀ x : w529675 K dep × Fin n, x.1 ∉ Set.range Sum.inl → v604374 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have w616343 : K.w765278 Z (K.w581994 _) (v604374 K dep τ) y₀ (K.w485201 60) 100 1 :=
    w745768 K w592180.num Sum.inl Z _ _ _ _ _ _ w651147.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (w529675 K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ w727006.card.1
  obtain ⟨U, h, hU⟩ := w427422 K w592180.num Z (K.v687841 (v115716 K dep)) (K.w581994 _) (v604374 K dep τ) y₀ w651147
    (w257927 w592180.num fun x => (w727006.size x).2) hcard w616343
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    w821279 := hdisj
    w279447 := fun x c => w106164.1 (x, c)
    w993046 := fun x c => w805796.1 (x, c)
    w024166 := w651147
    w495615 := w040040
    w370594 := hy₀
    w595336 := w616343
    w377796 := ⟨w181829, hyp⟩
    w000284 := fun ω => (hΘ ω).2.1
    w801304 := fun ω => w745768 K w592180.num (v929462 K dep τ) Z _ _ _ _ _ _ w651147.1 w727006.w999859
      w727006.kind.2 (w727006.w806920 ω).1 (w727006.w806920 ω).2 (hΘ ω).2.1
    w427422 := hU }⟩

end w439130.w906888.w682013.v992012
