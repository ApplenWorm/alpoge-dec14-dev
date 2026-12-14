import P.M63038
import P.M34353
import P.M13486
import P.M94872
import P.M72826
set_option autoImplicit false

noncomputable section
namespace w258468.w296979.S
open MvPolynomial IntermediateField Set Module GT
variable {k L : Type} [Field k] [Field L] [Algebra k L]
theorem hyp {n : ℕ} {w : Option (Fin n) → L} (tb : IsTranscendenceBasis k (w ∘ some)) :
    ∃ R : MvPolynomial (Fin (n + 1)) k, aeval (w ∘ finSuccEquiv n) R = 0 ∧ ∀ P, aeval (w ∘ finSuccEquiv n) P = 0 → R ∣ P := by
  have w784294 : (fun o : Option (Fin n) => o.elim (w none) (w ∘ some)) = w := funext (by rintro (_ | _) <;> rfl)
  have w173738 : ¬ AlgebraicIndependent k w := fun i => (tb.1.option_iff_transcendental (w none)).1 (w784294.symm ▸ i) (tb.isAlgebraic.1 _)
  obtain ⟨R, z, p⟩ := (RingHom.ker_isPrime (aeval (R := k) w)).exists_mem_prime_of_ne_bot (mt algebraicIndependent_iff_ker_eq_bot.2 w173738)
  have a := w258468.w186993.S.v780494 (a := w none) tb.1 p (w784294.symm ▸ z)
  rw [w784294] at a
  refine ⟨rename (finSuccEquiv n).symm R, ?_, fun P u => ?_⟩
  · rw [aeval_rename, Function.comp_assoc, Equiv.self_comp_symm]; exact z
  · have := map_dvd (rename (finSuccEquiv n).symm) (a.1 (rename (finSuccEquiv n) P) (by rwa [aeval_rename]))
    rwa [rename_rename, Equiv.symm_comp_self, rename_id_apply] at this
theorem v675756 {n : ℕ} (D : Fin n → Derivation k L L) (j : ℕ) (g : L) : v703907 D j g ↔ g ∈ w803620.w392597 D j := by
  refine ⟨fun h => w803620.w106561.2 fun O o => ?_, fun h O o o' => ?_⟩
  · obtain ⟨a, u, e⟩ := h O o.1 o.2
    refine ⟨fun i => u i, fun i => (u i).2, ?_⟩
    rw [one_mul, ← map_pow]
    exact (O.valuation_le_iff _ _).2 ⟨a, e.symm⟩
  · obtain ⟨u, hu, l⟩ := w803620.w106561.1 h O ⟨o, o'⟩
    rw [one_mul, ← map_pow] at l
    obtain ⟨a, e⟩ := (O.valuation_le_iff _ _).1 l
    exact ⟨a, fun i => ⟨u i, hu i⟩, e.symm⟩
theorem w109547 (w761743 : w803620.w942037) : w258468.S.w886509 := by
  intro va w236842 k L _ _ _ _ _ n v z D gt tb w293545 ev
  have w357546 : w803620.w387038 z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun w293545 a) b).trans Matrix.one_apply⟩
  have sp : ∀ j, Submodule.span k {g | v703907 D j g} = w803620.w392597 D j := fun j => by
    rw [show {g | v703907 D j g} = (w803620.w392597 D j : Set L) from Set.ext (v675756 D j), Submodule.span_eq]
  have lv := w761743 k L gt.1 (Fin n) z D w357546
  have : SetLike.GradedMonoid (w803620.w392597 D) :=
    { one_mem := (v675756 D 0 1).1 fun O _ _ => ⟨1, fun _ => 1, by rw [pow_zero, mul_one]; rfl⟩
      mul_mem := fun i j _ _ a b => (lv i).2.1 j (Submodule.mul_mem_mul a b) }
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ 2 ^ (n + 12) := ⟨_, rfl⟩
  obtain ⟨g, w586492, a, w, w247127, w187560, w850106⟩ := w258468.w840271.S.v343061 gt.1 tb (va n k L z D gt.1 w803620.w824401.w281695 tb w293545 gt m hm.ge)
    fun _ O _ _ => ⟨1, fun _ => 1, by rw [Matrix.det_isEmpty, one_pow, mul_one]; rfl⟩
  simp only [sp] at w850106
  obtain ⟨R, z, h⟩ := hyp w247127
  have d := v952775 hm (v957260 (hm ▸ Nat.two_pow_pos _) _ h (w803620.w392597 D) (fun j => (lv j).1) (ev.mono fun j u => by rwa [sp] at u) w586492 ((v675756 D m g).1 a) fun i => w850106 _)
  have f := w236842 k L (n + 1) R.totalDegree _ (w ∘ finSuccEquiv n) ⟨{R}, fun A e => (congrArg _ e).le, rfl⟩ (gen z h)
    (by rwa [(finSuccEquiv n).surjective.range_comp])
  have l := (Nat.cast_le (α := ℕ∞)).2 (Nat.pow_le_pow_right two_pos d)
  exact ⟨f.1.trans l, fun W _ _ q => (f.2 W q).trans l⟩
end w258468.w296979.S
