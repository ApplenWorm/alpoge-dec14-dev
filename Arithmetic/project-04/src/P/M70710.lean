import P.M92971
import P.M19391
import P.M47174
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace w456828.B
open MvPolynomial w077334.w618655 w077334.v734797 Z Set
open Fintype (card)
namespace Z
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem w236634 (h : v992012 g P) (l : g ≤ g' := by omega) : v992012 g' P := (w283160 σ σ g g' P P).1 l h
theorem w034423 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := (w283160 σ σ 0 0 0 0).2.2.1 i
theorem w932599 {m : ℤ} (h : m.natAbs ≤ 2 ^ g) : v992012 g (C m : MvPolynomial σ ℤ) := (w283160 σ σ g 0 0 0).2.2.2.1 m h
theorem w277002 : v992012 g (0 : MvPolynomial σ ℤ) := (w283160 σ σ g 0 0 0).2.1
theorem w747348 : v992012 g (1 : MvPolynomial σ ℤ) := w932599 Nat.one_le_two_pow
theorem w053666 (h : v992012 g P) (h' : v992012 g Q) : v992012 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]; exact (w283160 σ σ g 0 P _).2.2.2.2.2.1 h ((w283160 σ σ g 0 Q 0).2.2.2.2.1 h')
theorem w108574 (h : v992012 g P) (h' : v992012 g' Q) : v992012 (g + g') (P * Q) := (w283160 σ σ g g' P Q).2.2.2.2.2.2.1 h h'
theorem w925887 (h : v992012 g P) (f : σ → τ) : v992012 g (rename f P) := (w283160 σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 h f
theorem w122795 {R : MvPolynomial (Option σ) ℤ} (h : v992012 g R) (j) : v992012 g ((optionEquivLeft ℤ σ R).coeff j) :=
  ((w283160 σ σ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R h).2 j
variable {A : Type} [CommRing A] {t : τ → A}
theorem w336717 {f : σ → τ} (i : f.Injective) (h : w536890 g (t ∘ f)) (l : g ≤ g') : w536890 g' t :=
  let ⟨H, a, b, c⟩ := h; ⟨_, (map_ne_zero_iff _ (rename_injective f i)).2 a, w236634 (w925887 b f), (aeval_rename _ _ _).trans c⟩
theorem w979580 (h : w536890 g t) (l : g ≤ g') : w536890 g' t := let ⟨H, a, b, c⟩ := h; ⟨H, a, w236634 b, c⟩
theorem w039935 (i : τ) [Nontrivial A] (l : 1 ≤ g) : w913216 g t (t i) := ⟨X i, 1, w236634 (w034423 i), w747348, by simp, by simp⟩
theorem w179871 (f : σ → τ) {a} (h : w913216 g (t ∘ f) a) (l : g ≤ g') : w913216 g' t a :=
  let ⟨p, q, a, b, c, d⟩ := h
  ⟨_, _, w236634 (w925887 a f), w236634 (w925887 b f), by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩
end Z

theorem rel : w243048 := by
  intro γ ι κ _ _ M g Y hM hY h
  obtain ⟨Ω₀, _, _, _, c₀, i⟩ := gen γ
  obtain ⟨μ, R, b, n, r, k⟩ := v301926 γ ι κ Ω₀ M g Y c₀ hM hY
  refine ⟨μ, fun e => n (by rw [e, map_zero]), w236634 b, ?_⟩
  rintro Ω _ _ c ⟨y, s⟩
  by_contra o
  obtain ⟨Ω', _, _, _, φ, -⟩ := w884758 Ω
  refine h Ω₀ c₀ ((k Ω' (φ ∘ c) ?_ fun q m => ?_).1 ⟨φ ∘ y, fun l => ?_⟩) (w390991.2 i)
  · rwa [← w468006, map_ne_zero]
  · rw [algebraicIndependent_iff.1 i q (r q m).2, map_zero]
  · rw [← Sum.comp_elim, ← w468006, s, map_zero]

variable {L τ κ σ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype σ] {g k M : ℕ} {y : τ → L} {w : κ → L} {u : σ → L}
theorem w889322.v896483 (F : w889322 g y w) (q : ∀ i, w913216 k (Sum.elim y w) (u i)) (w320304 : g ≤ k) (c : card τ < card σ)
    (hM : card τ + card κ + (card κ + card σ) ≤ M) : w536890 (w429958 M (k + 2)) u := by
  choose H H0 w448691 w891873 using F.2.2
  choose a b ha hb n using q
  obtain ⟨μ, o, m, h⟩ := rel σ _ _ M (k + 2) (v956908 H a b) (by simpa only [Fintype.card_sum] using hM) (by
    rintro ((l | l) | i | i)
    · exact w236634 (w925887 (w448691 l) _)
    · exact w236634 (w053666 (w108574 (w925887 (w122795 (w448691 l) _) _) (w034423 _)) w747348)
    · exact w053666 (w108574 (w925887 (hb i) _) (w034423 _)) (w236634 (w925887 (ha i) _))
    · exact w053666 (w108574 (w925887 (hb i) _) (w034423 _)) w747348)
    fun Ω _ _ c' s i => c.not_ge (by simpa only [Nat.card_eq_fintype_card] using w376738 s i)
  exact ⟨μ, o, m, h L u (w917026.2 ⟨y, w, fun l => ⟨w891873 l, lead F.1 (H0 l)⟩, n⟩)⟩
theorem w889322.v616128 (F : w889322 g y w) (q : ∀ i, w913216 k w (u i)) (w320304 : g < k) (c : card σ ≤ g) (h : ¬ AlgebraicIndependent ℤ u) :
    w536890 (w429958 (3 * g) (k + 2)) u := by
  classical
  obtain ⟨T, i, n⟩ := w604298 (w390991.1 F.1) h
  have := F.2.1
  have : card T ≤ card τ := Fintype.card_le_of_injective _ Subtype.val_injective
  obtain ⟨μ, o, b, e⟩ := F.v896483 (u := Sum.elim (fun t : T => y t) u) (M := 3 * g) (by
    rintro (t | l)
    exacts [w039935 (t := Sum.elim y w) (.inl t) (by omega), w179871 (t := Sum.elim y w) .inr (q l) le_rfl]) w320304.le
    (by simpa only [Nat.card_eq_fintype_card] using n) (by rw [Fintype.card_sum]; omega)
  obtain ⟨a, m⟩ := ne_zero_iff.1 ((map_ne_zero_iff _ (sumAlgEquiv ℤ T σ).injective).2 o)
  exact ⟨_, m, (w283160 T σ _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ b a, v010477 i e a⟩

theorem v784864 : w655437 := by
  intro L τ κ _ _ _ _ g y w a F q
  have := F.2.1
  refine w979580 (F.v896483 (u := fun o : Option τ => o.elim a y) (k := g + 1) (M := 2 * g + 1) ?_ (by omega) (by simp) (by rw [Fintype.card_option]; omega)) ?_
  · rintro (_ | t)
    exacts [w179871 (t := Sum.elim y w) .inr q (by omega), w039935 (t := Sum.elim y w) (.inl t) (by omega)]
  · have x : ∀ {j}, Le j (T 0 g) g := .v570375 (w433651 0 g)
    unfold w429958
    exact w560616 8 0 (.pow (.add (.add (.add (.add x .v952775) .v952775) (.add (.mul .v952775 x) .v952775)) .v952775)
      (.mul .v952775 (.pow (.add (.add (.mul .v952775 x) .v952775) .v952775) .v952775)))

end w456828.B
