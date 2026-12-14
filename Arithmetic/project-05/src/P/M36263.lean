module
public import P.M22139

@[expose] public section

namespace w439130.V.w052580

open w596018

private def w489395 {K F G : Type} [Field K] [Field F] [Field G] [Algebra F K] [Algebra G K]
    (A : Subalgebra F K) (S : Subalgebra G K) (h : (A : Set K) = S) : A ≃+* S where
  toFun a := ⟨a, by rw [← SetLike.mem_coe, ← h]; exact a.2⟩
  invFun s := ⟨s, by rw [← SetLike.mem_coe, h]; exact s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem w331055 {K F G : Type} [Field K] [Field F] [Field G]
    [Algebra F K] [Algebra G K] (A : Subalgebra F K) (S : Subalgebra G K)
    (h : (A : Set K) = S) (q : PrimeSpectrum A) :
    ∃ q' : PrimeSpectrum S, ∀ y : K,
      (∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ A) ↔
        (∃ s : S, s ∉ q'.asIdeal ∧ (s : K) * y ∈ S) := by
  let e := w489395 A S h
  refine ⟨⟨q.asIdeal.comap e.symm, Ideal.comap_isPrime _ _⟩, fun y => ?_⟩
  have hm : ∀ z : K, z ∈ A ↔ z ∈ S := fun z => by
    rw [← SetLike.mem_coe, h, SetLike.mem_coe]
  constructor
  · rintro ⟨s, hs, hy⟩
    exact ⟨e s, by simpa [Ideal.mem_comap] using hs, (hm _).1 hy⟩
  · rintro ⟨s, hs, hy⟩
    exact ⟨e.symm s, by simpa [Ideal.mem_comap] using hs, (hm _).2 hy⟩

theorem w074838 : w368768 := by
  intro w723516 w776756 k _ _ V D d j q
  obtain ⟨q', hq'⟩ := w331055 (K := V.K) (d.v399641.w667821 j) _
    (w723516 k V d.θ d.w633198 d.w743562 j) q
  obtain ⟨x, hx, hreg⟩ := w776756 k V ⟨j / 2, by have := j.isLt; omega⟩ q'
  exact ⟨x, hx, fun y => (hq' y).trans (hreg y)⟩

end w439130.V.w052580
