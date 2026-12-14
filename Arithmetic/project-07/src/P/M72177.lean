module
public import P.M60333

@[expose] public section

noncomputable section
namespace w439130.V.w874488.v798222
open w351061 MvPolynomial

section Value
variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

theorem v994837 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem v767216 : z.val 0 = 0 := by rw [v994837 z (zero_mem _)]; exact map_zero z.φ

theorem v511997 : z.val 1 = 1 := by rw [v994837 z (one_mem _)]; exact map_one z.φ

theorem v854966 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [v994837 z ha, v994837 z hb, v994837 z (add_mem ha hb), ← map_add]; rfl

theorem v939105 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [v994837 z ha, v994837 z hb, v994837 z (mul_mem ha hb), ← map_mul]; rfl

theorem v855644 {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, v511997]
  | succ n ih => rw [pow_succ, pow_succ, v939105 z (pow_mem ha n) ha, ih]

theorem v009364 (n : ℕ) : z.val (n : K) = n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, v767216]
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, v854966 z (natCast_mem _ n) (one_mem _), ih, v511997]

theorem v082918 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, v767216]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, v854966 z (h a) (sum_mem fun i _ => h i), ih]

theorem w427006 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.prod_empty, Finset.prod_empty, v511997]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, v939105 z (h a) (prod_mem fun i _ => h i), ih]

theorem v122144 {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← v939105 z ha ha', mul_inv_cancel₀ h0, v511997]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

theorem w921950 {σ : Type} (ξ : σ → K) (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    aeval ξ p ∈ z.A ∧ z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let w714578 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval w714578 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval w714578 p).2
  refine ⟨hmem, ?_⟩
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval w714578 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ w714578) = fun i => z.val (ξ i) := funext fun i => (v994837 z (hξ i)).symm
  rw [v994837 z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

end Value

section Cover
variable (P : Pair) {F : Type} [Field F] (z : v294081 P.K F)

theorem w484975 (hx : ∀ b, P.x b ∈ z.A) (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (b : Fin (P.M + 1))
    (p : MvPolynomial (Fin (P.M + 1)) ℤ) :
    w806722 P b p ∈ z.A ∧ z.val (w806722 P b p) = aeval (fun i => z.val (P.x i) / z.val (P.x b)) p := by
  have hξ : ∀ i, P.x i / P.x b ∈ z.A := fun i => by rw [div_eq_mul_inv]; exact mul_mem (hx i) (hxi b)
  obtain ⟨h1, h2⟩ := w921950 z _ hξ p
  refine ⟨h1, ?_⟩
  have h3 : (fun i => z.val (P.x i / P.x b)) = fun i => z.val (P.x i) / z.val (P.x b) := by
    funext i
    rw [div_eq_mul_inv (P.x i), v939105 z (hx i) (hxi b), (v122144 z (hx b) (hxi b) (P.x_ne b)).1,
      div_eq_mul_inv (z.val (P.x i))]
  rw [w806722, h2, h3]

theorem w768791 {m k N : ℕ} {f : Fin N → P.K} (C : v748001 P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (b : Fin (P.M + 1)) :
    ∑ t with C.w667821 t = b, aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.r t * C.s t) = (C.den : F) := by
  rw [← v009364 z C.den, ← C.partition b,
    v082918 z _ (fun t => w806722 P b (C.r t * C.s t)) fun t => (w484975 P z hx hxi b _).1]
  exact Finset.sum_congr rfl fun t _ => ((w484975 P z hx hxi b _).2).symm

theorem w907692 {m k N : ℕ} {f : Fin N → P.K} (C : v748001 P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hf : ∀ i, f i ∈ z.A) (w513829 : ∀ t a l, P.w965591 (C.u t a l) ∈ z.A)
    (t : Fin C.w497879) (i : Fin N) :
    aeval (fun j => z.val (P.x j) / z.val (P.x (C.w667821 t))) (C.s t) *
        (z.val (f i) / z.val (P.x (C.w667821 t)) ^ k) =
      ∑ a, aeval (fun j => z.val (P.x j) / z.val (P.x (C.w667821 t))) (C.c t i a) *
        ∏ l, z.val (P.w965591 (C.u t a l)) := by
  have he : f i / P.x (C.w667821 t) ^ k = f i * (P.x (C.w667821 t))⁻¹ ^ k := by rw [inv_pow, div_eq_mul_inv]
  have hm : f i / P.x (C.w667821 t) ^ k ∈ z.A := by rw [he]; exact mul_mem (hf i) (pow_mem (hxi _) k)
  have hL : z.val (w806722 P (C.w667821 t) (C.s t) * (f i / P.x (C.w667821 t) ^ k)) =
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.w667821 t))) (C.s t) *
        (z.val (f i) / z.val (P.x (C.w667821 t)) ^ k) := by
    rw [v939105 z (w484975 P z hx hxi _ _).1 hm, (w484975 P z hx hxi _ _).2, he,
      v939105 z (hf i) (pow_mem (hxi _) k), v855644 z (hxi _), (v122144 z (hx _) (hxi _) (P.x_ne _)).1,
      div_eq_mul_inv (z.val (f i)), inv_pow]
  have hR : z.val (∑ a, w806722 P (C.w667821 t) (C.c t i a) * ∏ l, P.w965591 (C.u t a l)) =
      ∑ a, aeval (fun j => z.val (P.x j) / z.val (P.x (C.w667821 t))) (C.c t i a) *
        ∏ l, z.val (P.w965591 (C.u t a l)) := by
    rw [v082918 z _ (fun a => w806722 P (C.w667821 t) (C.c t i a) * ∏ l, P.w965591 (C.u t a l))
      fun a => mul_mem (w484975 P z hx hxi _ _).1 (prod_mem fun l _ => w513829 t a l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [v939105 z (w484975 P z hx hxi _ _).1 (prod_mem fun l _ => w513829 t a l), (w484975 P z hx hxi _ _).2,
      w427006 z _ _ fun l => w513829 t a l]
  rw [← hL, ← hR, C.expand t i]

theorem w737646 {m k N : ℕ} {f : Fin N → P.K} (C : v748001 P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hu : ∀ t a l i, C.u t a l i ∈ z.A) (hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A)
    (t : Fin C.w497879) (a : Fin C.w982453) (l : Fin m) (i : Fin P.n) (j : Fin P.r) :
    z.val (C.u t a l i) ≠ 0 ∧ ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.w667821 t))) (C.s t) *
          aeval (fun j => z.val (P.x j) / z.val (P.x (C.w667821 t))) (P.g j) ^ n * z.val (C.u t a l i) =
        aeval (fun j => z.val (P.x j) / z.val (P.x (C.w667821 t))) p ∧
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.w667821 t))) (C.s t) *
          aeval (fun j => z.val (P.x j) / z.val (P.x (C.w667821 t))) (P.g j) ^ n * (z.val (C.u t a l i))⁻¹ =
        aeval (fun j => z.val (P.x j) / z.val (P.x (C.w667821 t))) p' := by
  obtain ⟨hu0, hj⟩ := C.unit t a l i
  obtain ⟨n, p, p', e1, e2⟩ := hj j
  have w573381 := v122144 z (hu t a l i) (hui t a l i) hu0
  refine ⟨w573381.2, n, p, p', ?_, ?_⟩
  · have h := congrArg z.val e1
    rw [v939105 z (w484975 P z hx hxi _ _).1 (hu t a l i), (w484975 P z hx hxi _ _).2,
      (w484975 P z hx hxi _ _).2, map_mul, map_pow] at h
    exact h
  · have h := congrArg z.val e2
    rw [v939105 z (w484975 P z hx hxi _ _).1 (hui t a l i), (w484975 P z hx hxi _ _).2,
      (w484975 P z hx hxi _ _).2, map_mul, map_pow, w573381.1] at h
    exact h

end Cover

end w439130.V.w874488.v798222
