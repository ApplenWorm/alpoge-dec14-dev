import Mathlib

set_option autoImplicit false
noncomputable section
namespace w803620.w599509
open Submodule Set
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem w857491 {V G : Submodule F K} {z : K} (h : ∀ f ∈ G, z * f ∈ V) (k : ℕ) : ∀ f ∈ G ^ k, z ^ k * f ∈ V ^ k := by
  induction k with
  | zero => intro f hf; rw [pow_zero] at hf; rw [pow_zero, pow_zero, one_mul]; exact hf
  | succ k ih =>
    intro f hf
    rw [pow_succ] at hf
    rw [pow_succ, pow_succ]
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [mul_mul_mul_comm]; exact Submodule.mul_mem_mul (ih a ha) (h b hb)
    · rw [mul_add]; exact add_mem ha hb

theorem v780494 {I : Type} {V : Submodule F K} {f : I → K} (h : ∀ i, f i ∈ V) (s : Finset I) : ∏ i ∈ s, f i ∈ V ^ s.card := by
  induction s using Finset.cons_induction with
  | empty => exact one_le.1 (pow_zero V).ge
  | cons a s n ih => rw [Finset.prod_cons, Finset.card_cons, pow_succ, mul_comm (f a)]; exact Submodule.mul_mem_mul ih (h a)

theorem v454453 {V : Submodule F K} {X : K} {l W : ℕ} (hW : 0 < W) {e : Fin l → K} (δ : Fin l → ℤ) (h0 : ∀ j, e j ≠ 0) (hX : X ∈ V) (h : ∀ j, X * e j ∈ V) :
    ∃ u ∈ V ^ (W * l), (∏ j, e j ^ δ j) * X ^ (W * l) = (∏ j, e j ^ (δ j / W)) ^ W * u := by
  have : ∀ j, ∃ u ∈ V ^ W, e j ^ δ j * X ^ W = (e j ^ (δ j / W)) ^ W * u := fun j => by
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (δ j) (b := W) (by omega))
    have := Int.emod_lt_of_pos (δ j) (b := W) (by omega)
    obtain ⟨d', rfl⟩ : ∃ d', W = d + d' := ⟨W - d, by omega⟩
    refine ⟨_, (pow_add V d d').ge (Submodule.mul_mem_mul (Submodule.pow_mem_pow V (h j) d) (Submodule.pow_mem_pow V hX d')), ?_⟩
    conv_lhs => rw [← Int.ediv_mul_add_emod (δ j) (d + d' : ℕ), hd, zpow_add₀ (h0 j), zpow_mul, zpow_natCast, zpow_natCast]
    ring
  choose u hu k using this
  refine ⟨∏ j, u j, by simpa [pow_mul] using v780494 hu Finset.univ, ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, pow_mul, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => k j

theorem v537254 (Φ : ℕ → Submodule F K) {V G : Submodule F K} {I : Type} {X E L : I → K} {a : K} {p q m W r N : ℕ}
    (step : ∀ i ρ w c, (∀ v ∈ V ^ (c + p), ρ * v ∈ Φ w) → ∀ v ∈ V ^ c, ρ * E i * L i * X i ^ p * v ∈ Φ (w + q)) (w763331 : ∀ i, L i ≠ 0)
    (hg : ∀ i, ∀ f ∈ G, X i / L i ^ m * f ∈ V) (ha : ∀ i, ∃ u ∈ V ^ r, a * X i ^ r = E i ^ W * u)
    (w511153 : V ^ (p * (m * W) + W + r * m + N) ≤ span F (range (X ^ (p * (m * W) + W + r * m))) * V ^ N) (h0 : V ^ (p * (m * W) + W + r * m + N) ≤ Φ 0) (J : ℕ) :
    ∀ f ∈ G ^ (W * J), ∀ v ∈ V ^ (p * (m * W) + W + r * m + N), a ^ (m * J) * f * v ∈ Φ (q * m * W * J) := by
  have it : ∀ i ρ w k c, (∀ v ∈ V ^ (c + p * k), ρ * v ∈ Φ w) → ∀ v ∈ V ^ c, ρ * (E i * L i * X i ^ p) ^ k * v ∈ Φ (w + q * k) := fun i ρ w k => by
    induction k with
    | zero => exact fun c h v w573381 => by simpa using h v w573381
    | succ k ih =>
      intro c h v w573381
      have := step i _ _ c (ih (c + p) (by rwa [add_assoc, add_comm p])) v w573381
      convert this using 1
      · rw [mul_add, mul_one, add_assoc]
      · ring
  induction J with
  | zero =>
    intro f hf v w573381
    rw [mul_zero, pow_zero] at hf
    rw [mul_zero, mul_zero, pow_zero, one_mul]
    exact h0 (by simpa only [one_mul] using Submodule.mul_mem_mul hf w573381)
  | succ J ih =>
    intro f hf v w573381
    rw [mul_add, mul_one, pow_add] at hf
    refine Submodule.mul_induction_on hf (fun f hf f' hf' => ?_) fun x y hx hy => by rw [mul_add _ x, add_mul]; exact add_mem hx hy
    refine Submodule.mul_induction_on (w511153 w573381) (fun t ht n hn => ?_) fun x y hx hy => by rw [mul_add _ x]; exact add_mem hx hy
    rw [mul_comm t, ← mul_assoc]
    refine (span_le (p := (Φ _).comap (LinearMap.mulLeft F _))).2 ?_ ht
    rintro _ ⟨i, rfl⟩
    obtain ⟨u, hu, e⟩ := ha i
    have := it i _ _ (m * W) (W + r * m + N) (by rw [add_comm, ← add_assoc, ← add_assoc]; exact ih f hf) _
      (by rw [pow_add, pow_add, pow_mul]; exact Submodule.mul_mem_mul (Submodule.mul_mem_mul (w857491 (hg i) W f' hf') (Submodule.pow_mem_pow _ hu m)) hn)
    change a ^ (m * (J + 1)) * (f * f') * n * X i ^ (p * (m * W) + W + r * m) ∈ Φ (q * m * W * (J + 1))
    convert this using 1
    · congr 1; ring
    · have e' : a ^ m * X i ^ (r * m) = E i ^ (m * W) * u ^ m := by rw [pow_mul, ← mul_pow, e, mul_pow, ← pow_mul, mul_comm W]
      have l : L i ^ (m * W) * (X i / L i ^ m) ^ W = X i ^ W := by rw [pow_mul, ← mul_pow, mul_div_cancel₀ _ (pow_ne_zero _ (w763331 i))]
      rw [mul_pow, mul_pow, ← pow_mul, mul_add m, mul_one, pow_add, pow_add, pow_add]
      generalize (X i / L i ^ m) ^ W = z at l ⊢
      generalize L i ^ (m * W) = y at l ⊢
      rw [← l]
      linear_combination (a ^ (m * J) * f * f' * n * X i ^ (p * (m * W)) * y * z) * e'

end w803620.w599509
