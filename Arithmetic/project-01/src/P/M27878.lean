module
public import P.M94985

@[expose] public section

namespace w439130.w611278.v160468

open w194980

variable {p g n n' : ℕ} {ι B S R K B' S' R' K' : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S'] [CommRing R']
  [CommRing K'] [Algebra B' S'] [Algebra R' K']

private theorem w872018 [Fact p.Prime] [CharP K' p] (D : Derivation R' K' K')
    (x y : K') : D (x ^ p * y) = x ^ p * D y := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K',
    CharP.cast_eq_zero, zero_smul, smul_zero, add_zero, smul_eq_mul]

private theorem w425741 (D : Derivation R' K' K') (r : R') (x : K') :
    D (algebraMap R' K' r * x) = algebraMap R' K' r * D x := by
  rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def]

private theorem w663235 {α β T : Type} [CommRing T] [Fintype α] [Fintype β]
    (f : α → T) (x : β → T) (q : α → β → T) :
    ∑ i, f i * ∑ a, x a * q i a = ∑ a, x a * ∑ i, f i * q i a := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {𝒟 : w194980 g n n' ι B S R K} {w767104 : w194980 g n n' ι B' S' R' K'}

private theorem w907922 [Fact p.Prime] [CharP K' p] (φ : 𝒟.w556910 w767104) (c : Fin g)
    (z : K) : w767104.field c (φ.onFun z) ^ p =
      ∑ a, algebraMap R' K' (φ.matrix c a) ^ p * φ.onFun (𝒟.field a z) ^ p := by
  rw [φ.w162249, sum_pow_char]
  simp [Algebra.smul_def, mul_pow]

private theorem w156756 [Fact p.Prime] [CharP K' p] (𝒟 : w194980 g n n' ι B S R K)
    (ρ : S →+* K') (X : Fin g → K') (hX : ∀ v, ∑ a, ρ (𝒟.w452204 a v) ^ p * X a = 0)
    (a : Fin g) : X a = 0 := by
  obtain ⟨m, u, v, -, hd⟩ := 𝒟.dual 𝒟.origin a
  have key : X a = ∑ i, ρ (u i) ^ p * ∑ b, ρ (𝒟.w452204 b (v i)) ^ p * X b := by
    simp_rw [Finset.mul_sum, ← mul_assoc, ← mul_pow, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← sum_pow_char, ← map_sum, hd]
    simp [apply_ite ρ, ite_pow, (Fact.out : p.Prime).ne_zero]
  rw [key]
  simp [hX]

theorem w555968 : w932736 := by
  intro w756927 p _ g n n' ι B S R K B' S' R' K' I _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒟 w767104 φ ε δ ϖ ε' δ'
    w778160 t w hϖ hφ hε hδ a
  choose w621211 hlift w365541 using hϖ
  obtain ⟨η, hη, w820528, w514617, w716064⟩ := hφ
  let h : S → K' := fun v =>
    algebraMap R' K' w * η v - ∑ i, algebraMap R' K' (t i) * φ.onFun (w621211 i v)
  have w560890 : w221475 p (φ.onFun.comp 𝒟.red) 0 h := by
    have := (hη.v305283 (algebraMap R' K' w)).v121055 (w221475.v078602 Finset.univ
      (fun i => algebraMap R' K' (t i)) _ _ fun i _ => (hlift i).w710936.map φ.onFun)
    convert this using 1
    simp only [φ.w333324, ← map_mul, ← map_sum, hε, sub_self]
  have hB : ∀ b, h (algebraMap B S b) = 0 := fun b => by
    simp only [h, w820528, (hlift _).map_algebraMap, φ.w333324, ← map_mul, ← map_sum,
      hδ, sub_self]
  obtain ⟨γ, w354342, w639332⟩ := w756927 p g n n' ι B S R K K' 𝒟 (φ.onFun.comp 𝒟.red) h w560890 hB
  have hγ : γ a ∈ w767104.v124024 n := fun c => by
    obtain ⟨m, u, v, huv, hd⟩ := 𝒟.dual c a
    rw [w639332 a m u v hd, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    refine mul_mem (pow_mem (φ.w934828 c _ (𝒟.w851562 c _ (huv i).1)) p) ?_
    simp only [h, mul_sub, Finset.mul_sum, mul_left_comm (w767104.pole c ^ n)]
    refine sub_mem (mul_mem (algebraMap_mem _ _) (w514617 c _ (huv i).2))
      (Subalgebra.sum_mem _ fun j _ => mul_mem (algebraMap_mem _ _) ?_)
    rw [← φ.w560113, ← map_pow, ← map_mul]
    exact φ.w934828 c _ ((hlift j).w321705 c _ (huv i).2)
  have hx : ∀ v a', φ.onFun.comp 𝒟.red (𝒟.w452204 a' v) = φ.onFun (𝒟.field a' (𝒟.red v)) :=
    fun v a' => by rw [RingHom.comp_apply, 𝒟.w056959]
  have hε' : ∑ i, algebraMap R' K' (t i) * algebraMap R' K' (φ.w830426 (ε i)) =
      algebraMap R' K' w * algebraMap R' K' ε' := by
    simp only [← map_mul, ← map_sum, hε]
  have key : ∀ v b, ∑ a', φ.onFun.comp 𝒟.red (𝒟.w452204 a' v) ^ p *
      (algebraMap R' K' w * ∑ c, algebraMap R' K' (φ.matrix c a') ^ p * (w778160 c : Fin g → K') b -
        ∑ i, algebraMap R' K' (t i) *
          ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d) -
        w767104.field b (γ a')) = 0 := by
    intro v b
    simp only [hx]
    have e1 : w767104.field b (h v) = algebraMap R' K' w * w767104.field b (η v) -
        ∑ i, algebraMap R' K' (t i) * w767104.field b (φ.onFun (w621211 i v)) := by
      simp only [h, map_sub, map_sum, w425741]
    have e2 : w767104.field b (h v) =
        ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p * w767104.field b (γ a') := by
      rw [w354342 v, map_sum]
      simp only [w872018, hx]
    have w694113 : ∀ i, w767104.field b (φ.onFun (w621211 i v)) + algebraMap R' K' (φ.w830426 (ε i)) *
        φ.onFun (𝒟.red v) ^ (p - 1) * w767104.field b (φ.onFun (𝒟.red v)) =
        ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p *
          ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d) := by
      intro i
      rw [φ.w162249, φ.w162249]
      simp only [Algebra.smul_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      have := congrArg φ.onFun (w365541 i v d)
      simp only [map_add, map_mul, map_pow, map_sum, φ.w333324] at this
      simp only [mul_left_comm _ (algebraMap R' K' (φ.matrix b d)), ← Finset.mul_sum]
      linear_combination algebraMap R' K' (φ.matrix b d) * this
    have w447797 : ∑ i, algebraMap R' K' (t i) * w767104.field b (φ.onFun (w621211 i v)) =
        ∑ i, algebraMap R' K' (t i) * ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p *
          ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d) -
        (∑ i, algebraMap R' K' (t i) * algebraMap R' K' (φ.w830426 (ε i))) *
          (φ.onFun (𝒟.red v) ^ (p - 1) * w767104.field b (φ.onFun (𝒟.red v))) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← w694113 i]; ring
    have w033666 : ∑ c, w767104.field c (φ.onFun (𝒟.red v)) ^ p * (w778160 c : Fin g → K') b =
        ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p *
          ∑ c, algebraMap R' K' (φ.matrix c a') ^ p * (w778160 c : Fin g → K') b := by
      simp only [w907922, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have w574061 := w663235 (fun i => algebraMap R' K' (t i))
      (fun a' => φ.onFun (𝒟.field a' (𝒟.red v)) ^ p)
      fun i a' => ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d)
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (algebraMap R' K' w),
      ← Finset.mul_sum]
    linear_combination w574061 + e2 - e1 + w447797 - (φ.onFun (𝒟.red v) ^ (p - 1) *
      w767104.field b (φ.onFun (𝒟.red v))) * hε' - algebraMap R' K' w * w716064 v b -
      algebraMap R' K' w * w033666
  refine ⟨⟨γ a, hγ⟩, ?_⟩
  ext b
  have hX := w156756 𝒟 _ _ (key · b) a
  simp only [SetLike.val_smul, AddSubmonoidClass.coe_finsetSum, Algebra.smul_def, map_pow,
    Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.algebraMap_apply,
    w556910.push, SetLike.mk_smul_mk, v690442, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.coe_add, Pi.add_apply]
  linear_combination hX

end w439130.w611278.v160468
