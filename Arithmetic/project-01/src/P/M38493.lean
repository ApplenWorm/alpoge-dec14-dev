module
public import P.M19729

noncomputable section

namespace w439130.w611278.w960669
open v160468

public theorem w122260 : w908346 := by
  intro p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ℓ hℓ
  have w462571 : ∀ a (x : K), 𝒟.field a (x ^ p) = 0 := fun a x => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have w758933 : ∀ b c c', 𝒟.red (ℓ b c) ^ p - 𝒟.red (ℓ b c') ^ p ∈ 𝒟.overlap c c' :=
    fun b c c' => by rw [← sub_pow_char]; exact pow_mem (hℓ b c c') p
  choose z hz using fun b => 𝒟.cech (fun c => 𝒟.red (ℓ b c) ^ p) (w758933 b)
  have hχ : ∀ b, (fun b' => -𝒟.field b' (z b)) ∈ 𝒟.w382262 := fun b =>
    Submodule.mem_pi.2 fun b' _ c => by
      have h := 𝒟.w796442 b' c (hz b c)
      rwa [map_sub, w462571, zero_sub] at h
  refine ⟨fun b => ⟨_, hχ b⟩, fun D v d w600512 hdmem hd => ?_⟩
  set t : Fin g → K := fun a => ∑ b, algebraMap R K (𝒟.base (v a b)) ^ p * z b with ht
  have w560890 : w221475 p 𝒟.red (algebraMap R K 0) fun u =>
      𝒟.red (d 𝒟.origin u) ^ p - ∑ a, t a * 𝒟.red (𝒟.w452204 a u) ^ p := by
    have h := (w235182 𝒟.red (d 𝒟.origin)).v121055 (w221475.v078602 Finset.univ t
      (fun _ => 0) (fun a u => 𝒟.red (𝒟.w452204 a u) ^ p)
      fun a _ => w235182 𝒟.red (𝒟.w452204 a))
    rwa [show (0 : K) - ∑ a, t a * 0 = algebraMap R K 0 by simp] at h
  have hrep : ∀ c u, 𝒟.red (d 𝒟.origin u) ^ p - ∑ a, t a * 𝒟.red (𝒟.w452204 a u) ^ p =
      𝒟.red (d c u) ^ p + ∑ a, ∑ b, algebraMap R K (𝒟.base (v a b)) ^ p *
        (𝒟.red (ℓ b c) ^ p - z b) * 𝒟.red (𝒟.w452204 a u) ^ p := fun c u => by
    have h1 : 𝒟.red (d 𝒟.origin u) = 𝒟.red (d c u) + ∑ a, ∑ b,
        algebraMap R K (𝒟.base (v a b)) * 𝒟.red (ℓ b c) * 𝒟.red (𝒟.w452204 a u) := by
      rw [hd c u]
      simp [map_sum, Algebra.smul_def, 𝒟.w539188, mul_assoc]
    rw [h1, add_pow_char, sum_pow_char]
    simp only [sum_pow_char, mul_pow, ht, Finset.sum_mul, mul_sub, sub_mul,
      Finset.sum_sub_distrib]
    ring_nf
  refine ⟨_, ⟨w560890, fun x => ?_, fun c u hu => ?_⟩, fun u b' => ?_⟩
  · simp [w600512, 𝒟.w539188, Fact.out (p := p.Prime) |>.ne_zero]
  · rw [hrep c u, mul_add, Finset.mul_sum]
    have hF : ∀ a, 𝒟.red (𝒟.w452204 a u) ∈ 𝒟.w667821 c := fun a => by
      rw [← 𝒟.w056959]; exact 𝒟.w995902 a c _ (𝒟.w851562 c u hu)
    refine add_mem (mul_mem (pow_mem (𝒟.w020495 c) _)
      (pow_mem (𝒟.w851562 c _ (hdmem c u hu)) _)) (sum_mem fun a _ => ?_)
    rw [Finset.mul_sum]
    refine sum_mem fun b _ => ?_
    rw [show ∀ w y q : K, 𝒟.pole c ^ n * (w * y * q) = w * (𝒟.pole c ^ n * y) * q by
      intros; ring]
    exact mul_mem (mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _) (hz b c))
      (pow_mem (hF a) _)
  · have h1 : ∀ a, 𝒟.field b' (t a) =
        ∑ b, algebraMap R K (𝒟.base (v a b)) ^ p * 𝒟.field b' (z b) := fun a => by
      simp only [ht, map_sum, Derivation.leibniz, w462571, smul_eq_mul, mul_zero, add_zero]
    clear w560890 hrep w758933 hℓ hz hdmem hd w600512
    simp only [map_zero, zero_mul, zero_add, map_sub, map_sum, Derivation.leibniz, w462571,
      smul_eq_mul, mul_zero, h1, 𝒟.w056959, Submodule.coe_sum, Finset.sum_apply,
      Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, map_pow, mul_neg,
      Finset.sum_neg_distrib, zero_sub, add_zero, Pi.mul_apply, Pi.pow_apply, Pi.algebraMap_apply]

end w439130.w611278.w960669
