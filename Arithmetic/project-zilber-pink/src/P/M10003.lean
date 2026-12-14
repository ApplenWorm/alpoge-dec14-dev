import P.M70851

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w236753
open Matrix w174642.B
open w810138 (v460876 w300491 w613553 w467740 w238469 w499241 w040329 v886128 toR w217070 v804937 v972529 w129794)
variable {g n : ℕ} {b : Fin n → v460876 g ℤ}
theorem w607332 (inj : Function.Injective (v153280 ℤ b)) (sp : ∀ i, w238469 (b i)) (w020667 : ∀ A, w238469 A → ∃ a, v153280 ℤ b a = A) : ∃ L, v574918 L b := by
  choose c hc using fun i j => w020667 (b i * b j - b j * b i) (w133299 (sp i) (sp j))
  have z : ∀ x, v153280 ℤ b x = ∑ i, x i • b i := fun _ => rfl
  have k : ∀ i x, v153280 ℤ b ((of fun k j => c i j k) *ᵥ x) = b i * v153280 ℤ b x - v153280 ℤ b x * b i := fun i x => by
    rw [show (of fun k j => c i j k) *ᵥ x = ∑ j, x j • c i j from funext fun k => by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, z x, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hc, smul_sub, mul_smul_comm, smul_mul_assoc]
  refine ⟨⟨fun i => of fun k j => c i j k, fun i j k => congrFun (inj (a₁ := c i j) (a₂ := -c j i) (by
    rw [map_neg, hc, hc, neg_sub])) k, fun i j => w604243 fun x => inj ?_⟩, inj, sp, w020667, fun i j => (hc i j).symm⟩
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_sub, k, k, k, k, sum_mulVec, map_sum]
  simp only [smul_mulVec, map_smul, k, smul_sub, Finset.sum_sub_distrib, ← smul_mul_assoc, ← Finset.sum_mul, of_apply]
  simp only [smul_mul_assoc]
  simp only [← mul_smul_comm, ← Finset.mul_sum]
  rw [← z (c i j), hc]
  noncomm_ring
theorem w363979 (l1 : v804937) (w285968 : w129794) (pt : w174642.w188430) (on : w174642.w242089) {L : w148367 n} (h : v574918 L b) : ∃ y m π, w568521 ⟨n, L, y, m⟩ (v153280 ℚ b) π := by
  have p0 : ∀ τ, ∃ x, τ ∈ w499241 g → w040329 τ = (2 : ℝ) • v153280 ℝ b x := fun τ => by
    by_cases t : τ ∈ w499241 g
    · obtain ⟨x, hx⟩ := h.w246833 ((l1 g).1 τ t).2.1
      exact ⟨(2 : ℝ)⁻¹ • x, fun _ => by rw [map_smul, hx, smul_inv_smul₀ two_ne_zero]⟩
    · exact ⟨0, fun u => absurd u t⟩
  choose π hπ using p0
  obtain ⟨τ₀, t₀⟩ := (l1 g).2.2.2
  let c : w174642.v748001 L (π τ₀) g 0 := ⟨fun i => v886128 (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.w843041 (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => w666946 (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀, (((l1 g).1 _ t₀).2.2.2.2 _).2 (by
      rw [Fin.sum_univ_zero, add_zero, hπ _ t₀, w845736]; simp only [w978149])⟩
  have io : ∀ x, c.v463679 x = (2 : ℝ) • v153280 ℝ b x := fun x => by
    rw [w290572, w232181, Fin.sum_univ_zero, add_zero, w698773, w845736]; simp only [c, w978149]
  have w628036 : ∀ τ ∈ w499241 g, c.w878349 τ (π τ) := fun τ t => w740267 c l1 t ((hπ τ t).trans (io _).symm)
  have o := w628036 _ t₀
  have m : π τ₀ ∈ w715738 L := open w174642.w990842 in
    ⟨w778835 c (w479350 l1 o), .of_dotProduct_mulVec_pos (w735293 w804354 (w650301 _)) fun y w253539 => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, w891079, ← trace_neg, ← mul_neg]
      refine w379283 (w179971 l1 w285968 o) ?_ fun e => w253539 (h.w843041 ((w105234 (h.w154094 y) fun u _ => ?_).trans (map_zero _).symm))
      · have a := w566642 c y
        have b := w333101 c (w479350 l1 o) y
        change _ = _ * -ad L ℝ (w456816 L _ *ᵥ y)
        generalize ad L ℝ (w456816 L _ *ᵥ y) = E at *
        generalize w456816 L _ = θ at *
        linear_combination (norm := noncomm_ring) w589363 c ℝ * b - a * θ
      · obtain ⟨x, hx⟩ := h.w246833 (w952811 u u)
        rw [← hx, ← h.w059037, e, zero_mulVec, map_zero]⟩
  refine ⟨_, m, π, h.w843041, fun A => ⟨h.w246833, fun ⟨x, e⟩ => e ▸ h.w154094 x⟩,
    fun a => ⟨fun ⟨c, e⟩ => ⟨_, e ▸ (w608722 c).symm⟩, fun ⟨B, e⟩ => ?_⟩, h.w059037,
    ⟨fun τ t => w174642.w990842.w309647 pt m (w628036 τ t), fun τ t τ' t' e => (l1 g).2.1 t t' (by rw [hπ τ t, hπ τ' t', e]), fun x hx => ?_⟩,
    fun τ t => (hπ τ t).trans (by simp only [w875959, toR, w978149]; rfl)⟩
  · obtain ⟨c, rfl⟩ := h.w020667 B (w679049 (e ▸ h.w154094 a))
    exact ⟨c, h.w843041 (e.trans (w608722 c))⟩
  · obtain ⟨τ, o⟩ := on g n 0 L _ c m x hx
    exact ⟨τ, o.1.1, w785766 c ((w628036 τ o.1.1).2.symm.trans o.2)⟩
theorem w788206 {A B : v460876 g ℤ} {a c : ℕ} (h : ∀ p q, (A p q).natAbs ≤ a) (k : ∀ p q, (B p q).natAbs ≤ c) (p q) :
    ((A * B) p q).natAbs ≤ (g + g) * (a * c) := by
  rw [mul_apply]
  exact (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun r _ =>
    (Int.natAbs_mul _ _).trans_le (Nat.mul_le_mul (h p r) (k r q))).trans_eq (by simp))
theorem w475519 (g : ℕ) : ∃ n ≤ (g + g) * (g + g), ∃ (L : w148367 n) (b : Fin n → v460876 g ℤ), v574918 L b ∧ (∀ i p q, (b i p q).natAbs ≤ g + g) ∧
    ∀ i k j, (L.c i k j).natAbs ≤ 2 * (g + g) ^ 4 := by
  classical
  have j := J_squared (Fin g) ℤ
  let e := Fintype.equivFin (Sym2 (w613553 g))
  let S := fun x : Fin _ → ℤ => (of fun p q => x (e s(p, q)) : v460876 g ℤ)
  let b := fun i => -(S (Pi.single i 1) * J (Fin g) ℤ)
  have r : ∀ x, v153280 ℤ b x = -(S x * J (Fin g) ℤ) := fun x => by
    rw [show S x = ∑ i, x i • S (Pi.single i 1) from Matrix.ext fun p q => by simp [S, Matrix.sum_apply, Pi.single_apply],
      Finset.sum_mul, ← Finset.sum_neg_distrib, show v153280 ℤ b x = ∑ i, x i • b i from rfl]
    simp only [b, smul_mul_assoc, smul_neg]
  have k : ∀ i, ∃ p q, ∀ x, x i = (v153280 ℤ b x * J (Fin g) ℤ) p q := e.surjective.forall.2 (Sym2.ind fun p q => ⟨p, q, fun x => by
    rw [r, neg_mul, mul_assoc, j, mul_neg, neg_neg, mul_one]; rfl⟩)
  obtain ⟨L, h⟩ := w607332 (b := b) (fun x y u => funext fun i => let ⟨_, _, k⟩ := k i; by rw [k x, k y, u]) (fun i => by
    have s : (S (Pi.single i 1))ᵀ = S (Pi.single i 1) := Matrix.ext fun p q => congrArg (fun k => (Pi.single i 1 : _ → ℤ) (e k)) Sym2.eq_swap
    simp [b, w238469, s, J_transpose, mul_assoc]) fun A a => by
      have s : (A * J (Fin g) ℤ)ᵀ = A * J (Fin g) ℤ := by
        rw [transpose_mul, J_transpose]
        rw [w238469] at a
        linear_combination (norm := noncomm_ring) J (Fin g) ℤ * a * J (Fin g) ℤ - J (Fin g) ℤ * Aᵀ * j - j * (A * J (Fin g) ℤ)
      obtain ⟨x, u⟩ : ∃ x, S x = A * J (Fin g) ℤ := ⟨fun i => Sym2.lift ⟨A * J (Fin g) ℤ, fun p q => congrFun₂ s q p⟩ (e.symm i),
        Matrix.ext fun p q => congrArg (Sym2.lift _) (e.symm_apply_apply s(p, q))⟩
      exact ⟨x, by rw [r, u, mul_assoc, j, mul_neg, neg_neg, mul_one]⟩
  have u : ∀ p q, (J (Fin g) ℤ p q).natAbs ≤ 1 := by rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have v : ∀ i p q, (b i p q).natAbs ≤ g + g := fun i p q => (Int.natAbs_neg _).trans_le ((w788206 (a := 1) (fun p q => by
    simp only [S, of_apply, Pi.single_apply]; split_ifs <;> simp) u p q).trans_eq (mul_one _))
  refine ⟨_, (Fintype.card_le_of_surjective (fun p : w613553 g × w613553 g => s(p.1, p.2)) (Sym2.ind fun p q => ⟨(p, q), rfl⟩)).trans_eq (by simp),
    L, b, h, v, fun i l j => ?_⟩
  obtain ⟨p, q, k⟩ := k l
  rw [k fun l => L.c i l j, show v153280 ℤ b _ = _ from (h.lie i j).symm]
  exact (w788206 (fun p q => (Int.natAbs_sub_le _ _).trans (add_le_add (w788206 (v i) (v j) p q) (w788206 (v j) (v i) p q))) u p q).trans_eq (by ring)
end w581521.w234091.w236753
