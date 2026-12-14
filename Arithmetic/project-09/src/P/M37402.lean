import P.M74246
import P.M66878
import P.M60024

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)

theorem w469701 {β : Type} [Fintype β] {V : β → v936915} {w : β → ℝ} {I : Finset v642603}
    (h : w153885 V w I) : w931289 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, w883264])⟩

theorem w885131 : w028047 := by
  intro w763812 w850199 w806775 A d n ι _ _ K dep τ w592180 w353262
  obtain ⟨w007733, w488858, -, -, -, -, -, w101481, w087863, -⟩ := w763812.var
  have w727006 := w850199 K dep τ w592180.num w353262
  have w460362 := w806775 K w592180.num (w529675 K dep)
  obtain ⟨w496742, I₁, -, w106164⟩ := w101481 (∅ : Finset v642603) (v115716 K dep ∘ Sum.inl)
  obtain ⟨w694143, I₂, hdisj, w805796⟩ := w101481 I₁ (v115716 K dep ∘ Sum.inr)
  have w146002 := w087863 w496742 (v115716 K dep ∘ Sum.inl) 0 0 w694143 (fun _ _ => 0) (v115716 K dep ∘ Sum.inr)
    (fun _ => 0) I₁ I₂ w805796 hdisj (by intro b x y h; rfl) w106164.1 (w469701 w106164)
    (fun _ => le_rfl) (by simp [v780494])
  have w651147 : w931289 (Sum.elim w496742 w694143) (v115716 K dep) 0 := by
    convert w146002 using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have w923137 : w931289 (Sum.elim w496742 w694143 ∘ Sum.inl) (v115716 K dep ∘ Sum.inl) 0 :=
    w007733 _ _ _ w651147 ⟨Sum.inl, Sum.inl_injective⟩
  have w040040 : w931289 (Sum.elim w496742 w694143 ∘ v929462 K dep τ) (v115716 K dep ∘ v929462 K dep τ) 0 :=
    w007733 _ _ _ w651147 ⟨v929462 K dep τ, w727006.w999859⟩
  obtain ⟨y₀, -, hy₀, -⟩ := w592180.w580912 (Sum.elim w496742 w694143 ∘ Sum.inl) (v115716 K dep ∘ Sum.inl) (w959806 K dep τ)
    (fun x => ⟨(w727006.size (.inl x)).1, w488858 _ _ _ w923137 x⟩) w727006.card.2.1 w727006.sum.1
  obtain ⟨yp, w181829, hyp, -⟩ := w592180.w580912 (Sum.elim w496742 w694143) (v115716 K dep) (w656684 K dep τ)
    (fun x => ⟨(w727006.size x).1, w488858 _ _ _ w651147 x⟩) w727006.card.1 w727006.sum.2.1
  choose Θ hΘ using fun ω => w592180.w580912 (Sum.elim w496742 w694143 ∘ v929462 K dep τ) (v115716 K dep ∘ v929462 K dep τ)
    (w456816 K dep τ ω) (fun x => ⟨(w727006.size _).1, w488858 _ _ _ w040040 x⟩) w727006.card.2.2 (w727006.sum.2.2 ω)
  have ha0 : ∀ x : w529675 K dep × Fin n, x.1 ∉ Set.range Sum.inl → v604374 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim w496742 w694143
    y₀ := y₀
    yp := yp
    Θ := Θ
    w821279 := hdisj
    w279447 := fun x => w106164.1 x
    w993046 := fun x => w805796.1 x
    w024166 := w651147
    w495615 := w040040
    w370594 := hy₀
    w595336 := w460362.ext Sum.inl _ _ _ _ _ _ _ Sum.inl_injective (fun _ _ => rfl) ha0 hy₀
    w377796 := ⟨w181829, hyp⟩
    w000284 := fun ω => (hΘ ω).2.1
    w801304 := fun ω => w460362.ext (v929462 K dep τ) _ _ _ _ _ _ _ w727006.w999859 (w727006.w806920 ω).1
      (w727006.w806920 ω).2 (hΘ ω).2.1 }⟩

end w439130.E.w816080
