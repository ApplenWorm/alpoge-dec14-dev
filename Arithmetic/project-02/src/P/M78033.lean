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

private theorem w780165 {α β : Type} [Fintype α] [Fintype β] {U : α → v936915} {V : β → v936915} {u : α → ℝ} {v : β → ℝ}
    {I I' : Finset v642603} (hU : w931289 U u 0) (w116464 : ∀ a, DependsOn (U a) (I : Set v642603)) (hV : w153885 V v I')
    (w821279 : Disjoint I I') : w931289 (Sum.elim U V) (Sum.elim u v) 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, w087863, -⟩ := w439130.E.w730737
  simpa using w087863 U u 0 0 V (fun _ _ => 0) v (fun _ => 0) I I' hV w821279 (fun _ _ _ _ => rfl) w116464 hU
    (fun _ => le_rfl) (by simp [w357961.w080701.v780494])

theorem w885131 : w028047 := by
  intro w850199 w898679 w745768 w427422 A n ι _ _ K dep τ w592180 w353262
  obtain ⟨w007733, -, -, -, -, -, -, w101481, -⟩ := w439130.E.w730737
  have w727006 := w850199 K dep τ w592180.num w353262
  obtain ⟨w772680, I₀, -, w361248⟩ := w101481 (∅ : Finset v642603) (K.v687841 (v115716 K dep τ))
  obtain ⟨w496742, I₁, d₁, w106164⟩ := w101481 I₀ fun x : w001217 K dep => K.v687841 (v115716 K dep τ) (.inl x, ∅)
  obtain ⟨w694143, I₂, d₂, w805796⟩ := w101481 (I₀ ∪ I₁) fun x : w536022 dep => K.v687841 (v115716 K dep τ) (.inr x, ∅)
  have left : ∀ {V : v936915} {I : Finset v642603} (J : Finset v642603), DependsOn V (I : Set v642603) →
      DependsOn V ((I ∪ J : Finset v642603) : Set v642603) := fun _ h => h.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have right : ∀ {V : v936915} (I : Finset v642603) {J : Finset v642603}, DependsOn V (J : Set v642603) →
      DependsOn V ((I ∪ J : Finset v642603) : Set v642603) := fun _ _ h => h.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have w146002 := w780165 (w780165 (w469701 w361248) w361248.1 w106164 d₁)
    (Sum.rec (fun l => left I₁ (w361248.1 l)) fun x => right I₀ (w106164.1 x)) w805796 d₂
  let e : w529675 K dep × K.C → (w529675 K dep × K.C ⊕ w001217 K dep) ⊕ w536022 dep := fun l =>
    if l.2 = ∅ then Sum.map Sum.inr id l.1 else .inl (.inl l)
  have he : Function.Injective e := Function.LeftInverse.injective
    (g := Sum.elim (Sum.elim id fun x => (.inl x, ∅)) fun x => (.inr x, ∅)) (by
      rintro ⟨x | x, c⟩ <;> by_cases hc : c = ∅ <;> simp [e, hc])
  obtain ⟨Z, w512847⟩ : ∃ Z, Z = Sum.elim (Sum.elim w772680 w496742) w694143 ∘ e := ⟨_, rfl⟩
  have w651147 : w931289 Z (K.v687841 (v115716 K dep τ)) 0 := by
    convert w007733 _ _ _ w146002 ⟨e, he⟩ using 1
    funext ⟨x, c⟩
    rcases x with x | x <;> by_cases hc : c = ∅ <;> simp [e, hc]
  have w750049 : ∀ x c, c ≠ ∅ → DependsOn (Z (x, c)) (I₀ : Set v642603) := fun x c hc => by simpa [w512847, e, hc] using w361248.1 (x, c)
  have w492105 : ∀ x, DependsOn (Z (.inl x, ∅)) (I₁ : Set v642603) := fun x => by simpa [w512847, e] using w106164.1 x
  have w225860 : ∀ x, DependsOn (Z (.inr x, ∅)) (I₂ : Set v642603) := fun x => by simpa [w512847, e] using w805796.1 x
  have w923137 : w931289 (Z ∘ Prod.map Sum.inl id) (K.v687841 (v115716 K dep τ ∘ Sum.inl)) 0 :=
    w007733 _ _ _ w651147 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have w040040 : w931289 (Z ∘ Prod.map (v929462 K dep τ) id) (K.v687841 (v115716 K dep τ ∘ v929462 K dep τ)) 0 :=
    w007733 _ _ _ w651147 ⟨Prod.map (v929462 K dep τ) id, w727006.w999859.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := w898679 K w592180 (Z ∘ Prod.map Sum.inl id) (v115716 K dep τ ∘ Sum.inl) (w959806 K dep τ)
    w923137 (fun x => (w727006.size (.inl x)).1) w727006.card.2.1 w727006.sum.1
  obtain ⟨yp, w181829, hyp, -⟩ := w898679 K w592180 Z (v115716 K dep τ) (w656684 K dep τ) w651147
    (fun x => (w727006.size x).1) w727006.card.1 w727006.sum.2.1
  have w384333 : ∀ α : w536022 dep, K.v074912 (v190655.int α) ((v115716 K dep τ ∘ v929462 K dep τ) α) := fun α => by
    rw [← w727006.kind.2 α]
    exact (w727006.size _).1
  choose Θ hΘ using fun ω => w898679 K w592180 (Z ∘ Prod.map (v929462 K dep τ) id) (v115716 K dep τ ∘ v929462 K dep τ)
    (w456816 K dep τ ω) w040040 w384333 w727006.card.2.2 (w727006.sum.2.2 ω)
  have ha0 : ∀ x : w529675 K dep × Fin n, x.1 ∉ Set.range Sum.inl → v604374 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have w616343 : K.w765278 Z (K.w581994 _) (v604374 K dep τ) y₀ (K.w485201 60) 100 1 :=
    w745768 K w592180.num Sum.inl Z _ _ _ _ _ _ w651147.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  obtain ⟨U, h, w990904, hU⟩ := w427422 K w592180.num Z (v115716 K dep τ) I₀ (I₁ ∪ I₂) (v604374 K dep τ) y₀ w651147 w727006.card.1
    (Finset.disjoint_union_right.2 ⟨d₁, (Finset.disjoint_union_left.1 d₂).1⟩) w750049
    (Sum.rec (fun x => left I₂ (w492105 x)) fun x => right I₁ (w225860 x)) w616343
  exact ⟨{
    I₀ := I₀
    I := I₀ ∪ I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    w821279 := d₂
    w279447 := fun x c => if hc : c = ∅ then hc ▸ right I₀ (w492105 x) else left I₁ (w750049 _ c hc)
    w993046 := w225860
    side := ⟨Finset.subset_union_left, w750049, w990904⟩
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
