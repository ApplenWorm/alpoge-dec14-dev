module
public import P.M94985

@[expose] public section

namespace w439130.w611278.v160468

variable {p g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private def w068763 (p : ℕ) (𝒟 : w194980 g n n' ι B S R K) (ε : R) (δ' : S → K)
    (b : Fin g) (v : S) : K :=
  algebraMap R K ε * 𝒟.red v ^ (p - 1) * 𝒟.field b (𝒟.red v) + 𝒟.field b (δ' v)

private theorem w587220 [hp : Fact p.Prime] [CharP K p] (w873329 : w977795)
    (𝒟 : w194980 g n n' ι B S R K) {ε : R} {δ' : S → K}
    (w472162 : w221475 p 𝒟.red (algebraMap R K ε) δ') (b : Fin g) :
    w221475 p 𝒟.red 0 (w068763 p 𝒟 ε δ' b) := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  refine ⟨fun v w => ?_, fun v w => ?_⟩
  · have hc := w873329 p hp.out R K (𝒟.field b) (𝒟.red v) (𝒟.red w)
    simp only [w068763, map_add, w472162.map_add, map_sub, Derivation.leibniz,
      Derivation.map_algebraMap, smul_eq_mul, hc]
    ring
  · have w462571 : ∀ z : K, 𝒟.field b (z ^ p) = 0 := fun z => by
      rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    simp only [w068763, map_mul, w472162.map_mul, map_add, Derivation.leibniz, w462571,
      smul_eq_mul]
    rw [hq, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring

private theorem w466839 (𝒟 : w194980 g n n' ι B S R K) {ε : R} {δ : B → R}
    {δ' : S → K} (w472162 : ∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)) (b : Fin g)
    (x : B) : w068763 p 𝒟 ε δ' b (algebraMap B S x) = 0 := by
  simp [w068763, 𝒟.w539188, w472162]

private theorem w913929 (𝒟 : w194980 g n n' ι B S R K) {ε : R} {δ : B → R}
    {δ' : S → K} (w472162 : 𝒟.w076961 p ε δ δ') (b : Fin g) (c : ι) {v : S}
    (w573381 : v ∈ 𝒟.w360106 c) : 𝒟.pole c ^ n' * w068763 p 𝒟 ε δ' b v ∈ 𝒟.w667821 c := by
  have hx := 𝒟.w851562 c v w573381
  rw [w068763, mul_add]
  exact add_mem (mul_mem (pow_mem (𝒟.w020495 c) _) (mul_mem (mul_mem
    (Subalgebra.algebraMap_mem _ ε) (pow_mem hx _)) (𝒟.w995902 b c _ hx)))
    (𝒟.w796442 b c (w472162.w321705 c v w573381))

theorem w873010 : w225597 := by
  intro w873329 w354342 p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ δ' w472162
  choose γ hγ w637352 using fun b => w354342 p g n n' ι B S R K K 𝒟 𝒟.red
    (w068763 p 𝒟 ε δ' b) (w587220 w873329 𝒟 w472162.w710936 b)
    (w466839 𝒟 w472162.map_algebraMap b)
  have hmem : ∀ a b, γ b a ∈ 𝒟.v124024 n' := fun a b c => by
    obtain ⟨m, u, v, huv, hsum⟩ := 𝒟.dual c a
    rw [w637352 b a m u v hsum, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    exact mul_mem (pow_mem (𝒟.w851562 c _ (huv i).1) p)
      (w913929 𝒟 w472162 b c (huv i).2)
  refine ⟨fun a => ⟨fun b => γ b a, fun b _ => hmem a b⟩, δ', w472162, fun v b => ?_⟩
  refine (hγ b v).trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [𝒟.w056959]

end w439130.w611278.v160468
