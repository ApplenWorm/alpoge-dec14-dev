module
public import P.M62941

@[expose] public section

namespace w387988.w206840

open w439130.V.w618655

private theorem w553994 {α : Type} {T : Set α} (hT : 4 < T.encard) :
    ∃ w : Fin 5 → α, Function.Injective w ∧ ∀ j, w j ∈ T := by
  obtain ⟨t, htT, ht⟩ := Set.exists_subset_encard_eq (s := T) (k := 5) (Order.add_one_le_of_lt hT)
  have hfin : t.Finite := Set.finite_of_encard_eq_coe ht
  have hcard : hfin.toFinset.card = 5 := by
    rw [← ENat.natCast_inj, ← Set.Finite.encard_eq_coe_toFinset_card, ht]; rfl
  let e := hfin.toFinset.equivFin.symm
  refine ⟨fun j => (e (Fin.cast hcard.symm j) : α), fun i j hij => ?_, fun j => htT ?_⟩
  · simpa using e.injective (Subtype.ext hij)
  · exact (Set.Finite.mem_toFinset hfin).1 (e _).2

private theorem w118625.w019399 {α : Type} [PseudoMetricSpace α] {m n g b : ℕ} {S Γ : Set α}
    {p : Fin m → α} (hp : w118625 g S p) (f : Fin n ↪ Fin m) (hf : ∀ k, p (f k) ∈ Γ)
    (hgb : g ≤ b) : w118625 b (S ∩ Γ) (p ∘ f) :=
  ⟨hp.1.comp f.injective, fun k => ⟨hp.2.1 _, hf k⟩, fun _ _ => (hp.2.2 _ _).mono hgb⟩

private theorem w166672.comp {α : Type} [PseudoMetricSpace α] {m n b : ℕ} {T : Set α}
    {p : Fin m → α} (h : w166672 b T p) (f : Fin n → Fin m) : w166672 b T (p ∘ f) :=
  fun z hz k => h z hz (f k)

theorem w124956 : w133719 := by
  intro G G' hGG' w235963 w706694 w786326 w459568 g S p hS hp hp3
  have hG := hGG'.1
  have hb : G g ≤ G' g := hGG'.le (i := 1) le_rfl (by norm_num)
  have w659905 : G (G (G g)) ≤ G' g := hGG'.le (i := 3) le_rfl (by norm_num)
  have w545811 : g ≤ G (G g) := (hG.v269580 g).le.trans (hG.v269580 _).le
  rcases w459568 g S p hS hp hp3 with w752278 | ⟨Γ, hΓ, ⟨e, he⟩, hoff⟩
  · exact Or.inr fun z hz i => (w752278 z hz i).mono hb
  by_cases h4 : (S \ Γ).encard ≤ 4
  · exact Or.inl ⟨Γ, hΓ, h4, fun z hz i => (hoff z hz i).mono hb⟩
  obtain ⟨w, hw, w945463⟩ := w553994 (not_le.1 h4)
  have w867487 : w166672 (G g) (Set.range w) p := by
    rintro _ ⟨j, rfl⟩ i
    exact hoff _ (w945463 j) i
  refine Or.inr fun z hz i => ?_
  by_cases w242274 : z ∈ Γ
  swap
  · exact (hoff z ⟨hz, w242274⟩ i).mono hb
  have hon : w024773 (G (G g)) z (p (e 0)) ∧ w024773 (G (G g)) z (p (e 1)) := by
    rcases hΓ with ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩
    · let f : Fin 2 ↪ Fin 20 := (Fin.castLEEmb (by norm_num)).trans e
      have h := w706694 (G g) S hS a b c hab (p ∘ f) w
        (hp.w019399 f (fun k => he _) (hG.v269580 g).le) hw w945463 (w867487.comp f) z ⟨hz, w242274⟩
      exact ⟨h 0, h 1⟩
    · have h := w786326 (G g) S hS c r hr (p ∘ e) w (hp.w019399 e he (hG.v269580 g).le) hw w945463
        (w867487.comp e) z ⟨hz, w242274⟩
      exact ⟨h 0, h 1⟩
  have w713276 : p (e 0) ≠ p (e 1) := fun h => by simpa using e.injective (hp.1 h)
  obtain ⟨t, ht⟩ := hS z hz (p i) (hp.2.1 i)
  exact (w235963 (G (G g)) _ _ z (p i) w713276 ((hp.2.2 _ _).mono w545811) hon.1 hon.2
    ((hp.2.2 _ _).mono w545811) ((hp.2.2 _ _).mono w545811) ⟨t, by rw [dist_eq_norm, ht]⟩).mono w659905

theorem w489555 : w391921 :=
  fun G G' hL w235963 w706694 w786326 w459568 g S p hS hp hp3 =>
    (w124956 G G' hL w235963 w706694 w786326 w459568 g S p hS hp hp3).imp
      (fun ⟨Γ, hΓ, h4, _⟩ => ⟨Γ, hΓ, h4⟩) id

end w387988.w206840
