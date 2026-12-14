module
public import P.M94985

@[expose] public section

namespace w439130.w611278.v160468

variable {p g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private theorem w715426 (𝒟 : w194980 g n n' ι B S R K) {e : K} {η : S → K}
    (hη : w221475 p 𝒟.red e η) {c c' : ι} (hreg : ∀ w ∈ 𝒟.w360106 c', η w ∈ 𝒟.w667821 c')
    {v : S} (w573381 : v ∈ 𝒟.w360106 c) : η v ∈ 𝒟.overlap c c' := by
  obtain ⟨τ, hτ, w509497, θ, hθ, w161710⟩ := 𝒟.w732714 c c' v w573381
  have key : η v = θ ^ p * (η (τ * v) - 𝒟.red v ^ p * η τ) := by
    rw [hη.map_mul, add_sub_cancel_right, ← mul_assoc, ← mul_pow, w161710, one_pow, one_mul]
  rw [key]
  exact mul_mem (pow_mem hθ p) (sub_mem (𝒟.w688714 c c' (hreg _ w509497))
    (mul_mem (pow_mem (𝒟.w132310 c c' (𝒟.w851562 c v w573381)) p)
      (𝒟.w688714 c c' (hreg τ hτ))))

theorem w347208 : w185662 := by
  intro hloc w354342 p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ
  choose w571899 w943137 using hloc p g n n' ι B S R K 𝒟 ε δ hδ
  set o := 𝒟.origin
  have w560890 : ∀ c, w221475 p 𝒟.red 0 fun v => w571899 c v - w571899 o v := fun c => by
    have := (w943137 c).1.v121055 (w943137 o).1
    rwa [sub_self] at this
  choose k hk w637352 using fun c => w354342 p g n n' ι B S R K K 𝒟 𝒟.red _ (w560890 c) fun b => by
    rw [(w943137 c).2.1, (w943137 o).2.1, sub_self]
  have w758933 : ∀ a c c', k c a - k c' a ∈ 𝒟.overlap c c' := fun a c c' => by
    obtain ⟨m, u, v, huv, hu⟩ := 𝒟.dual c a
    rw [w637352 c a m u v hu, w637352 c' a m u v hu, ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    rw [← mul_sub, sub_sub_sub_cancel_right]
    exact mul_mem (pow_mem (𝒟.w132310 c c' (𝒟.w851562 c _ (huv i).1)) p)
      (sub_mem (𝒟.w132310 c c' ((w943137 c).2.2 _ (huv i).2))
        (w715426 𝒟 (w943137 c').1 (w943137 c').2.2 (huv i).2))
  choose z hz using fun a => 𝒟.cech (fun c => k c a) fun c c' => w758933 a c c'
  refine ⟨fun v => w571899 o v + ∑ a, z a * 𝒟.red (𝒟.w452204 a v) ^ p, ⟨?_, fun b => ?_, ?_⟩⟩
  · have := (w943137 o).1.add (w221475.v078602 Finset.univ z (fun _ => 0) _ fun a _ =>
      w235182 𝒟.red (𝒟.w452204 a))
    simpa only [mul_zero, Finset.sum_const_zero, add_zero] using this
  · simp [(w943137 o).2.1, (Fact.out : p.Prime).ne_zero]
  · intro c v w573381
    have e : 𝒟.pole c ^ n * (w571899 o v + ∑ a, z a * 𝒟.red (𝒟.w452204 a v) ^ p) =
        𝒟.pole c ^ n * w571899 c v -
          ∑ a, 𝒟.red (𝒟.w452204 a v) ^ p * (𝒟.pole c ^ n * (k c a - z a)) := by
      have hsum : ∑ a, 𝒟.red (𝒟.w452204 a v) ^ p * (𝒟.pole c ^ n * (k c a - z a)) =
          𝒟.pole c ^ n * (∑ a, 𝒟.red (𝒟.w452204 a v) ^ p * k c a -
            ∑ a, z a * 𝒟.red (𝒟.w452204 a v) ^ p) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hsum, ← hk c v]
      ring
    rw [e]
    refine sub_mem (mul_mem (pow_mem (𝒟.w020495 c) n) ((w943137 c).2.2 v w573381)) (sum_mem fun a _ => ?_)
    refine mul_mem (pow_mem ?_ p) (hz a c)
    rw [← 𝒟.w056959]
    exact 𝒟.w995902 a c _ (𝒟.w851562 c v w573381)

end w439130.w611278.v160468
