import P.M61470
import P.M80735
import P.M27874
set_option autoImplicit false

namespace w258468.w119371.C
open Set w803620 IntermediateField Classical
theorem w281308 (w676138 : w803620.w846000) (w102785 : w803620.w866873) (w420516 : w803620.w494866) (w342257 : w258468.W.w560818) (w457624 : w258468.W.w296086) : w258468.C.w383113 := by
  intro k K _ _ _ _ fg σ _ _
  refine ⟨fun O u i T d un hT => ?_, fun N x a a0 => ?_⟩
  · obtain ⟨⟨h, -, h1, h2⟩, w368920⟩ := w420516 k K fg σ O u i d
    obtain ⟨θ, χ, top, w368920⟩ := w368920 un
    obtain ⟨D, f, -⟩ := (w676138 k K fg σ u d.1).1
    obtain ⟨⟨-, o⟩, uo, -⟩ := w102785 k K fg σ O u i d
    obtain ⟨η, m, w504903⟩ := w416336 O top
    obtain ⟨A, s, hA⟩ := w050415 d o f w368920 top (insert η (insert h⁻¹ (T ∪ Finset.univ.image u))) (by
      simp only [Finset.forall_mem_insert, Finset.forall_mem_union, Finset.forall_mem_image]
      exact ⟨m, (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one]), hT, fun j _ => uo j⟩)
    replace w504903 : ∀ S : Set K, ↑A ⊆ S → adjoin k S = ⊤ := fun S l => w504903 S (l (s (by simp))) fun j => l (s (by simp))
    refine ⟨A, fun t m => s (by simp [m]), d, un, ⟨fun j => s (by simp), D, f, fun j a m => w342257 k K fg σ u D f A
      ⟨fun y => isAlgebraic_algebraMap (⟨y, (w504903 _ subset_rfl).ge trivial⟩ : adjoin k (A : Set K))⟩ _ fun U p => ?_⟩, fun a m => (hA a m).1, fun U l d' => (h2 U d').resolve_right fun v => ?_⟩
    · obtain ⟨l, w, e, q, -⟩ := id p
      have o' := (w102785 k K fg σ U w e q).1.2
      exact (w457624 k K fg σ A U (D j) p).1 (Algebra.adjoin k (A : Set K)) (fun b y => Algebra.subset_adjoin y) (w504903 _ Algebra.subset_adjoin)
        (fun b y => ⟨v121055 o' l b y, w376406 (D j) Algebra.subset_adjoin (fun c z => (hA c z).2 j) b y⟩) a trivial (m U o' l)
    · have := (U.valuation_le_one_iff _).2 (l h⁻¹ (s (by simp)))
      rw [map_inv₀, inv_le_one₀ (U.valuation.pos_iff.2 (O.valuation.ne_zero_iff.1 (h1.trans_ne one_ne_zero)))] at this
      exact v.not_ge this
  · refine (finite_iUnion fun z : Fin N × σ × (σ → Fin N) => w001209 (u := Function.update (fun j => x (z.2.2 j) / x z.1) z.2.1 a) (i := z.2.1) fg fun O d =>
      (w420516 k K fg σ O _ _ d).1.imp fun _ q => q.2).subset ?_
    rintro O ⟨v, c, -, -, u, i, d, q⟩
    have : Nonempty (Fin N) := ⟨c⟩
    choose! J w513829 using q
    refine mem_iUnion.2 ⟨(c, i, J), ?_⟩
    have := w186228.w215508 d a0 v
    rwa [w823946 (w := fun j => x (J j) / x c) w513829] at this
end w258468.w119371.C
