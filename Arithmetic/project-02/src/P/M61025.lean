import P.M84505
import P.M69557

noncomputable section
namespace w439130.v240138.w692647
open w563048.V IsLocalRing

namespace w032640
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem w136735 {U : ValuationSubring L} (hf : f ∈ U) : gen W.toSubring {f} ≤ v807956 W f U := fun x hx =>
  Subring.subset_closure ⟨f, .inl rfl, hf, 1, one_mem _, map_one _, by
    rw [one_mul]
    exact w832222.2 (isIntegral_algebraMap (R := gen W.toSubring {f}) (x := ⟨x, hx⟩))⟩

theorem w890826 [IsAlgClosed K] [w523590 K L] (P : v921748 K L) (a : K) (h : P.1 (f - algebraMap K L a) ≤ 1) :
    w243281 P f = w243281 P (f - algebraMap K L a) := by
  have e : P.ev f = a + P.ev (f - algebraMap K L a) := P.w362701 (by
    rw [map_add, ← sub_sub]
    exact P.w350113 h)
  rw [w243281, e, map_add, ← sub_sub]

end w032640

theorem w634626 (h : w043020) : w692647.v997034 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν w050328 i
  obtain ⟨w674330, w399631, hV, hb, hs⟩ := h.basic K L W hW
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q ν
  have on := ν.w256846 i
  have lw := h.w868155 K L W hW f ν.tr
  have lb := lw _ (hb (ν.w538610 i)).1
  have hQ : w889499 ν i (Q i) := (ν.centre i).symm
  have only : ∀ b : v782116 L W, b.1 ∈ w037300 W f → b.v807956 f = w989473 ν i → b = ν.w538610 i := fun b w937026 e =>
    by_contra fun ne => ν.off i (huniq _ b on w937026 e.symm (Ne.symm ne)).1
  have w841755 : ∀ z ∈ w989473 ν i, z ∈ (ν.w538610 i).1.V ∧ (ν.w538610 i).2.1 ((ν.w538610 i).1.v040221 z) ≤ 1 := fun z hz =>
    ((hb _).2 z).2.1.1 (lb.2.2.1 hz)
  have w717005 : ∀ P, w889499 ν i P → ∀ z ∈ w989473 ν i, P.1 z ≤ 1 ∧ P.ev z ∈ W := fun P e z hz =>
    ((hs P).2 z).2.1.1 ((lw _ (hs P).1).2.2.1 (e.ge hz))
  have small : ∀ P, w889499 ν i P → ∀ z ∈ w989473 ν i,
      (W.valuation (P.ev z) < 1 ↔ (ν.w538610 i).2.1 ((ν.w538610 i).1.v040221 z) < 1) := fun P e z hz =>
    ⟨fun s => (((hb _).2 z).2.2.1 ((((lw _ (hs P).1).2.2.2.2.2.2.2.1 _ (hb _).1).1 e z (e.ge hz)).2
      (((hs P).2 z).2.2.2 ⟨(w717005 P e z hz).1, s⟩))).2,
    fun s => (((hs P).2 z).2.2.1 (((lb.2.2.2.2.2.2.2.1 _ (hs P).1).1 e.symm z hz).2
      (((hb _).2 z).2.2.2 ⟨(w841755 z hz).1, s⟩))).2⟩
  have w057009 : ∀ z, z ∈ w989473 ν i ↔ z ∈ (ν.w538610 i).1.V ∧ ∀ P : v921748 K L, w889499 ν i P → P.1 z ≤ 1 := fun z =>
    ⟨fun hz => ⟨(w841755 z hz).1, fun P e => (w717005 P e z hz).1⟩, fun hz =>
      h.locality K L W hW f ν.tr _ (hb (ν.w538610 i)).1 ((hb _).2 f).1 z (fun b w937026 e => only b w937026 e ▸ hz.1) hz.2⟩
  obtain ⟨a, a1, o⟩ := w050328.1 (ν.w538610 i) (.inr ⟨i, rfl⟩)
  have w841399 : a ∈ W := (W.valuation_le_one_iff _).1 a1.le
  have w575353 : (ν.w538610 i).1.v040221 (f - algebraMap K L a) ≠ 0 := fun e => by simp [e, v921748.v121985] at o
  have lt : (ν.w538610 i).2.1 ((ν.w538610 i).1.v040221 (f - algebraMap K L a)) < 1 := (v921748.v456744 _ w575353).1 (by omega)
  have w249025 : f - algebraMap K L a ∈ (ν.w538610 i).1.V := sub_mem on.1 (((ν.w538610 i).1.above a).2 w841399)
  have fb : f ∈ (ν.w538610 i).ring := by
    have := add_mem (((hb _).2 _).2.1.2 ⟨w249025, lt.le⟩) (((hb (ν.w538610 i)).1 a).2 w841399)
    rwa [sub_add_cancel] at this
  have w752463 : ∀ c ∈ W, algebraMap K L c ∈ w989473 ν i := fun c hc => w032640.w136735 fb (w394308 hc)
  have w196036 : f ∈ w989473 ν i := w032640.w136735 fb (w551681 rfl)
  have ce : ∀ P, w889499 ν i P → ∀ z ∈ w989473 ν i, w243281 P z ∈ w989473 ν i := fun P e z hz =>
    sub_mem hz (w752463 _ (w717005 P e z hz).2)
  have w779036 := sub_mem w196036 (w752463 a w841399)
  have red : ∀ P, w889499 ν i P → (ν.w538610 i).1.v040221 (w243281 P f) = (ν.w538610 i).1.v040221 (f - algebraMap K L a) :=
    fun P e => by
      obtain ⟨w087246, w105579⟩ := w717005 P e _ w779036
      rw [w032640.w890826 P a w087246, w243281, (ν.w538610 i).1.w286203 w249025 (((ν.w538610 i).1.above _).2 w105579),
        (ν.w538610 i).1.w369072 ⟨_, w105579⟩,
        (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 ((small P e _ w779036).2 lt)), map_zero, sub_zero]
  have par := fun P (e : w889499 ν i P) => ((h.w069986 K L W hW f m Q ν).2 _ on (ν.off i) P e).2 _ (ce P e f w196036)
    (by rw [red P e, o]) (P.w350113 (w717005 P e f w196036).1)
  have away : ∀ P, w889499 ν i P → P ≠ Q i → P.1 (w243281 (Q i) f) = 1 := fun P e ne =>
    (w717005 P e _ (ce _ hQ f w196036)).1.eq_of_not_lt fun s => ne ((par _ hQ).2 P e s)
  refine ⟨⟨(par _ hQ).1, ce _ hQ f w196036, by rw [red _ hQ, o]⟩, only, w057009,
    fun P e => ⟨(par P e).1, fun ne => ⟨away P e ne, ?_⟩⟩,
    fun z hz => ⟨(w717005 _ hQ z hz).2, (w057009 _).2 ⟨?_, fun P e => ?_⟩, (w841755 z hz).2, small _ hQ z hz⟩⟩
  · rintro ⟨j, rfl⟩
    exact ne (congrArg Q (ν.inj (only _ (ν.w256846 j) ((ν.centre j).trans e))))
  · rw [← ValuationSubring.valuation_le_one_iff, map_div₀, (ν.w538610 i).1.w341591.1 ((red _ hQ).trans_ne w575353),
      div_one, ValuationSubring.valuation_le_one_iff]
    exact (w841755 _ (ce _ hQ z hz)).1
  · rw [map_div₀]
    by_cases ne : P = Q i
    · subst ne
      have w802905 := (par _ hQ).1
      have u0 : w243281 (Q i) f ≠ 0 := fun e => by simp [e, v921748.v121985] at w802905
      refine div_le_one_of_le₀ ?_ zero_le
      rw [(Q i).w719894 u0, w802905]
      exact w094055.v277543.1 ((Q i).w350113 (w717005 _ hQ z hz).1)
    · rw [away P e ne, div_one]
      exact (w717005 P e _ (ce _ hQ z hz)).1

end w439130.v240138.w692647
