module
public import P.M72248

@[expose] public section

namespace w439130.w611278

open MvPolynomial

private noncomputable def w497306 {n : ℕ} (f : MvPolynomial (Fin n) ℤ) : w310290 :=
  f.support.toList.map fun m => (List.ofFn fun i : Fin n => m i, f.coeff m)

private theorem w809021 {n : ℕ} (m : Fin n →₀ ℕ) (i : Fin n) :
    (List.ofFn fun j : Fin n => m j).getD i 0 = m i := by
  simp

private theorem w545222 {n : ℕ} (f : MvPolynomial (Fin n) ℤ) :
    (w497306 f).v324270 n = f := by
  unfold w497306 w310290.v324270
  rw [List.map_map, Finset.sum_map_toList]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp_apply, w809021, monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero (X i : MvPolynomial (Fin n) ℤ))]

private theorem w871606 {n : ℕ} (f : MvPolynomial (Fin n) ℤ) :
    ∀ t ∈ w497306 f, ∃ m ∈ f.support, ∀ i : Fin n, t.1.getD i 0 = m i := by
  intro t ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ht
  exact ⟨m, Finset.mem_toList.1 hm, w809021 m⟩

private theorem w445122 (w591321 : w868571) {n : ℕ} :
    ∀ (l : List w310290) (f : MvPolynomial (Fin n) ℤ),
      f ∈ Ideal.ofList (l.map (w310290.v324270 n)) →
      ∃ cs : List w310290, cs.length = l.length ∧ (w310290.w004896 (cs.zip l)).v324270 n = f
  | [], f, hf => by
    have w029106 : f = 0 := by simpa [Ideal.ofList] using hf
    exact ⟨[], rfl, by simp [w029106, w310290.w004896, w310290.v324270]⟩
  | a :: l, f, hf => by
    have w181343 : {x | x ∈ (a :: l).map (w310290.v324270 n)} =
        insert (a.v324270 n) {x | x ∈ l.map (w310290.v324270 n)} := by
      ext x
      simp
    rw [Ideal.ofList, w181343, Ideal.mem_span_insert] at hf
    obtain ⟨b, z, hz, rfl⟩ := hf
    obtain ⟨cs, hlen, hcs⟩ := w445122 w591321 l z hz
    refine ⟨w497306 b :: cs, by simp [hlen], ?_⟩
    have hsum := w591321.2.2.2.2.2.2.2.2.2.1 n
    rw [hsum, List.zip_cons_cons, List.map_cons, List.sum_cons, ← hsum, hcs,
      w545222]

theorem w161715 : w444904 := fun w591321 =>
  ⟨fun _ f => ⟨w497306 f, w545222 f, w871606 f⟩,
    fun _ l f hf => w445122 w591321 l f hf⟩

end w439130.w611278
