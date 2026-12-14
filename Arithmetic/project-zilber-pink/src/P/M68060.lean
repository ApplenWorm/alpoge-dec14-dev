import P.M43680

set_option autoImplicit false
noncomputable section
namespace w228282.w877848
open Matrix Complex NumberField w228282.w642562 w228282.w205746
open w230523 (v407895 w142498 w011396 v099498 w062698 w385834 w704041 Std w971331 w755921 IsRat w277309 w343542 w707904 v721114)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma w777936 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h : 1 ≤ a) (k : ℕ) : 1 ≤ a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; simpa using mul_le_mul' ih h

lemma w229817 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) {ζ : ℂ} {n : ℕ} (hn : 0 < n)
    (h : ζ ^ n = 1) : ν ζ ≤ 1 := by
  by_contra hc
  push_neg at hc
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h2 : ν ζ ≤ ν ζ ^ (k + 1) := by
    rw [pow_succ]; simpa using mul_le_mul' (w777936 hc.le k) (le_refl (ν ζ))
  have h3 : ν ζ ^ (k + 1) = 1 := by rw [← map_pow, h, map_one]
  exact absurd (hc.trans_le (h2.trans h3.le)) (lt_irrefl _)

lemma w280014 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (t : Γ) (ht : w793557 ν t) {β : Type}
    [DecidableEq β] (s : Finset β) (f : β → ℂ) (B : Γ) (hB : ∀ b ∈ s, ν (f b) ≤ B) :
    ν (∑ b ∈ s, f b) ≤ t ^ s.card * B := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hc : (insert a s).card = s.card + 1 := by simp [ha]
    rw [hc]
    have h3 := ih (fun b hb => hB b (Finset.mem_insert_of_mem hb))
    have h2 : ν (f a) ≤ t ^ s.card * B :=
      (hB a (Finset.mem_insert_self a s)).trans (by simpa using mul_le_mul' (w777936 ht.1 s.card) (le_refl B))
    calc ν (f a + ∑ b ∈ s, f b) ≤ t * max (ν (f a)) (ν (∑ b ∈ s, f b)) := ht.2 _ _
      _ ≤ t * (t ^ s.card * B) := mul_le_mul' (le_refl t) (max_le h2 h3)
      _ = t ^ (s.card + 1) * B := by rw [pow_succ, mul_assoc]; exact mul_left_comm _ _ _

lemma w161836 (k : IntermediateField ℚ ℂ) {κ : Type} (v : κ → ℂ) (h : w816339 k v) :
    ∃ R : ℂ, ∀ i, ∃ c ∈ k, v i = c * R := by
  by_cases h0 : ∃ i0, v i0 ≠ 0
  · obtain ⟨i0, w802658⟩ := h0
    exact ⟨v i0, fun i => ⟨v i / v i0, h i i0, (div_mul_cancel₀ _ w802658).symm⟩⟩
  · push_neg at h0
    exact ⟨0, fun i => ⟨0, zero_mem k, by simp [h0 i]⟩⟩

lemma w998844 (k : IntermediateField ℚ ℂ) {κ : Type} (v : κ → ℂ) (R : ℂ) (h : ∀ i, ∃ c ∈ k, v i = c * R) :
    w816339 k v := by
  intro i j
  obtain ⟨ci, hci, hi⟩ := h i
  obtain ⟨w391106, hcj, hj⟩ := h j
  rw [hi, hj]
  by_cases hR : R = 0
  · simp [hR, zero_mem]
  · rw [mul_div_mul_right _ _ hR]; exact div_mem hci hcj

lemma w547468 (a b : ℝ) : w230523.w221971 (a + b) = w230523.w221971 a * w230523.w221971 b := by
  unfold w230523.w221971; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma w791136 (a : ℝ) (n : ℕ) : w230523.w221971 a ^ n = w230523.w221971 (n * a) := by
  unfold w230523.w221971; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma w288815 (z : ℤ) : w230523.w221971 z = 1 := by
  unfold w230523.w221971
  rw [← Complex.exp_int_mul_two_pi_mul_I z]; congr 1; push_cast; ring

lemma w651788 (a : ℝ) : w230523.w221971 a ≠ 0 := Complex.exp_ne_zero _

lemma w464042 (E : Matrix ι ι ℤ) (x x' y : ι → ℝ) : v407895 E (x + x') y = v407895 E x y + v407895 E x' y := by
  unfold w230523.v407895; rw [add_dotProduct]

lemma w946608 (E : Matrix ι ι ℤ) (x y y' : ι → ℝ) : v407895 E x (y + y') = v407895 E x y + v407895 E x y' := by
  unfold w230523.v407895; rw [mulVec_add, dotProduct_add]

lemma w076601 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) (w112154 : w385834 E J θ) (N : ℕ) (hN : 0 < N)
    (x : ι → ℤ) : ∃ (r : ι → Fin N) (u : ℂ), u ^ (2 * N) = 1 ∧ ∀ P, w062698 E (v099498 N x) θ P = u * v510590 E θ N P r := by
  have w990699 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have w128625 : (0 : ℤ) < N := by exact_mod_cast hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let r : ι → Fin N := fun i => ⟨(x i % N).toNat, by
      have h1 := Int.emod_nonneg (x i) w990699
      have h2 := Int.emod_lt_of_pos (x i) w128625
      omega⟩
  let t : ι → ℤ := fun i => x i / N
  have hR : ∀ i, (((r i : ℕ)) : ℤ) = x i % N := fun i => Int.toNat_of_nonneg (Int.emod_nonneg _ w990699)
  have hx : v099498 N x = v099498 N (fun i => ((r i : ℕ) : ℤ)) + w011396 t := by
    funext i
    show (x i : ℝ) / N = ((((r i : ℕ)) : ℤ) : ℝ) / N + ((x i / N : ℤ) : ℝ)
    rw [hR]
    have hxi : (x i : ℝ) = ((x i % N : ℤ) : ℝ) + N * ((x i / N : ℤ) : ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv (x i) N).symm
    rw [hxi]
    field_simp
  obtain ⟨ε, hε2, hper⟩ : ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ Q, w230523.w221971 (v407895 E (w011396 t) Q / 2) * θ (Q + w011396 t) = ε * θ Q := by
    rcases w112154.w443008 t with hp | hp
    · exact ⟨1, by norm_num, fun Q => by simpa [w230523.w062698] using congrFun hp Q⟩
    · exact ⟨-1, by norm_num, fun Q => by simpa [w230523.w062698] using congrFun hp Q⟩
  set R : ι → ℤ := fun i => ((r i : ℕ) : ℤ) with w726349
  refine ⟨r, ε * w230523.w221971 (-(v407895 E (w011396 t) (v099498 N R)) / 2), ?_, ?_⟩
  · obtain ⟨z0, w333658⟩ : ∃ z0 : ℤ, v407895 E (w011396 t) (v099498 N R) * N = z0 := by
      refine ⟨t ⬝ᵥ E *ᵥ R, ?_⟩
      simp only [w230523.v407895, w230523.v099498, w230523.w011396, dotProduct, mulVec, Matrix.map_apply]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [mul_pow, pow_mul, hε2, one_pow, one_mul, w791136]
    have : ((2 * N : ℕ) : ℝ) * (-(v407895 E (w011396 t) (v099498 N R)) / 2) = ((-z0 : ℤ) : ℝ) := by
      push_cast; rw [← w333658]; ring
    rw [this, w288815]
  · intro P
    have w229796 := hper (P + v099498 N R)
    show w230523.w221971 (v407895 E (v099498 N x) P / 2) * θ (P + v099498 N x) = _ * (w230523.w221971 (v407895 E (v099498 N R) P / 2) * θ (P + v099498 N R))
    rw [hx, ← add_assoc]
    have key : w230523.w221971 (v407895 E (v099498 N R + w011396 t) P / 2) =
        w230523.w221971 (v407895 E (w011396 t) (P + v099498 N R) / 2) * w230523.w221971 ((v407895 E (v099498 N R) P - v407895 E (w011396 t) (v099498 N R)) / 2) := by
      rw [← w547468, w464042, w946608]; congr 1; ring
    have w362322 : w230523.w221971 (-(v407895 E (w011396 t) (v099498 N R)) / 2) * w230523.w221971 (v407895 E (v099498 N R) P / 2) =
        w230523.w221971 ((v407895 E (v099498 N R) P - v407895 E (w011396 t) (v099498 N R)) / 2) := by
      rw [← w547468]; congr 1; ring
    rw [key, mul_comm (w230523.w221971 (v407895 E (w011396 t) (P + v099498 N R) / 2)), mul_assoc, w229796, ← w362322]
    ring

lemma w959168 (w588913 : ℕ) (w527116 : 0 < w588913) (c : ι → Fin 2) :
    v099498 (2 * w588913) (fun i => (w588913 : ℤ) * ((c i : ℕ) : ℤ)) = w755921 c := by
  funext i
  have : (w588913 : ℝ) ≠ 0 := by exact_mod_cast w527116.ne'
  simp only [w230523.v099498, w230523.w755921]
  push_cast
  field_simp

theorem w232307 (w119855 : v998734) : v441779 := by
  intro ι _ _ E J θ A D M p k w112154 w449987 w396276 w668883 w646646 hM2
  obtain ⟨w588913, rfl⟩ := hM2
  intro N p'
  have w527116 : 0 < w588913 := by omega
  have hD : 0 < D := w668883.1
  have hN : 0 < N := by positivity
  obtain ⟨s, hs0, hsK⟩ := w396276 (Fin 2) A D w668883
  obtain ⟨y, hy⟩ : ∃ y : ι × Fin 2 → ℝ, ∀ i, y (i, 0) = 0 ∧ y (i, 1) = p i :=
    ⟨fun q => if q.2 = 1 then p q.1 else 0, fun i => by simp⟩
  have hp' : (fun i => ((D : ℝ)⁻¹ • w343542 (w277309 A) *ᵥ y) (i, 0)) = p' := by
    funext i
    simp only [p', Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hy, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, w230523.w343542, w230523.w277309, w228282.w343542, w416749, Matrix.map_apply, Matrix.of_apply, mul_zero,
      zero_add, Finset.mul_sum]
  obtain ⟨cc, hcc⟩ := w449987 (fun i => ((D : ℝ)⁻¹ • w343542 (w277309 A) *ᵥ y) (i, 1))
  let c1 : ι → ℤ := fun i => (w588913 : ℤ) * ((cc i : ℕ) : ℤ)
  set F := w062698 E (v099498 (2 * w588913) c1) θ (fun i => ((D : ℝ)⁻¹ • w343542 (w277309 A) *ᵥ y) (i, 1)) with w517647
  have hF : F ≠ 0 := by
    rw [w517647, w959168 w588913 w527116 cc]
    exact mul_ne_zero (w651788 _) hcc
  have hsF : s * F ≠ 0 := mul_ne_zero hs0 hF
  obtain ⟨cc', w626819⟩ := w449987 p'
  let w071674 : ι → Fin (2 * w588913) := fun i => ⟨w588913 * (cc' i : ℕ), by
    have h1 : (cc' i : ℕ) < 2 := (cc' i).2
    have h2 : w588913 * (cc' i : ℕ) ≤ w588913 * 1 := Nat.mul_le_mul_left _ (by omega)
    omega⟩
  have w375447 : v510590 E θ (2 * w588913) p' w071674 ≠ 0 := by
    have : v099498 (2 * w588913) (fun i => ((w071674 i : ℕ) : ℤ)) = w755921 cc' := by
      rw [← w959168 w588913 w527116 cc']
      funext i
      simp [w071674]
    show w062698 E (v099498 (2 * w588913) (fun i => ((w071674 i : ℕ) : ℤ))) θ p' ≠ 0
    rw [this]
    exact mul_ne_zero (w651788 _) w626819
  obtain ⟨w032096, hca⟩ : ∃ f : (ι → Fin (2 * w588913)) → ι × Fin 2 → ℤ, ∀ a i, f a (i, 0) = ((a i : ℕ) : ℤ) ∧ f a (i, 1) = c1 i :=
    ⟨fun a q => if q.2 = 1 then c1 q.1 else ((a q.1 : ℕ) : ℤ), fun a i => by simp⟩
  choose ζ X hζ hX using fun a => hsK (2 * w588913) w646646 (w032096 a)
  have w214820 : ∀ a, s * (v510590 E θ (2 * w588913) p' a * F) = ∑ m, ζ a m *
      (w062698 E (v099498 N (fun i => X a m (i, 0))) θ 0 * w062698 E (v099498 N (fun i => X a m (i, 1))) θ p) := by
    intro a
    have h := hX a y
    simp only [Fin.prod_univ_two] at h
    have e0 : (fun i => w032096 a (i, 0)) = fun i => ((a i : ℕ) : ℤ) := funext fun i => (hca a i).1
    have e1 : (fun i => w032096 a (i, 1)) = c1 := funext fun i => (hca a i).2
    have w253539 : (fun i => y (i, 0)) = 0 := funext fun i => (hy i).1
    have w223984 : (fun i => y (i, 1)) = p := funext fun i => (hy i).2
    rw [e0, e1, hp'] at h
    simp only [w253539, w223984] at h
    exact h
  let w : (ι → Fin N) × (ι → Fin N) → ℂ := fun q => v510590 E θ N p q.1 * v510590 E θ N 0 q.2
  have w220495 : ∀ a m, ∃ (ρ : ℂ) (q : (ι → Fin N) × (ι → Fin N)), ρ ^ (2 * N ^ 2) = 1 ∧
      ζ a m * (w062698 E (v099498 N (fun i => X a m (i, 0))) θ 0 * w062698 E (v099498 N (fun i => X a m (i, 1))) θ p) = ρ * w q := by
    intro a m
    obtain ⟨w575353, u0, hu0, h0⟩ := w076601 E J θ w112154 N hN (fun i => X a m (i, 0))
    obtain ⟨r1, u1, hu1, h1⟩ := w076601 E J θ w112154 N hN (fun i => X a m (i, 1))
    have hz : ζ a m ^ (2 * N ^ 2) = 1 := hζ a m
    have sq : ∀ u : ℂ, u ^ (2 * N) = 1 → u ^ (2 * N ^ 2) = 1 := by
      intro u hu; rw [show 2 * N ^ 2 = 2 * N * N by ring, pow_mul, hu, one_pow]
    refine ⟨ζ a m * u0 * u1, (r1, w575353), ?_, ?_⟩
    · rw [mul_pow, mul_pow, hz, sq u0 hu0, sq u1 hu1]; simp
    · rw [h0, h1]; simp only [w]; ring
  choose ρ q hρ hq using w220495
  have w691744 : ∀ a, ((s * F) • v510590 E θ (2 * w588913) p') a = ∑ m, ρ a m * w (q a m) := by
    intro a
    rw [Pi.smul_apply, smul_eq_mul, show s * F * v510590 E θ (2 * w588913) p' a = s * (v510590 E θ (2 * w588913) p' a * F) by ring,
      w214820 a]
    exact Finset.sum_congr rfl fun m _ => hq a m
  have hcard : Fintype.card (ι × Fin 2 → Fin (2 * D)) = (2 * D) ^ (2 * Fintype.card ι) := by
    simp [Fintype.card_fun, Fintype.card_prod, mul_comm]
  have w649543 : Le ((2 * D) ^ (2 * Fintype.card ι)) ((s * F) • v510590 E θ (2 * w588913) p') w := by
    intro Γ _ ν t ht
    apply Finset.sup_le
    intro a _
    rw [w691744 a, ← hcard, ← Finset.card_univ]
    refine w280014 ν t ht _ _ _ fun m _ => ?_
    rw [map_mul]
    calc ν (ρ a m) * ν (w (q a m)) ≤ 1 * v558972 ν w :=
          mul_le_mul' (w229817 ν (by positivity) (hρ a m))
            (Finset.le_sup (f := fun i => ν (w i)) (Finset.mem_univ (q a m)))
      _ = v558972 ν w := one_mul _
  constructor
  · intro w626069 w671926
    obtain ⟨w088162, w683248⟩ := w119855.2.2 _ _ (v510590 E θ N p) (v510590 E θ N 0) w626069 w671926
    have hx0 : (s * F) • v510590 E θ (2 * w588913) p' ≠ 0 := by
      intro h
      have := congrFun h w071674
      rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      exact mul_ne_zero hsF w375447 this
    obtain ⟨hAx, hpx⟩ := (w119855.1 _ _ ((s * F) • v510590 E θ (2 * w588913) p') w _ w649543).2 w088162 hx0
    obtain ⟨w049447, w031730⟩ := (w119855.2.1 _ _ hAx).1 (s * F)⁻¹ (inv_ne_zero hsF)
    rw [inv_smul_smul₀ hsF] at w049447 w031730
    refine ⟨w049447, ?_⟩
    rw [w031730]
    have w004207 : w958879 w = w958879 (v510590 E θ N p) + w958879 (v510590 E θ N 0) := w683248
    rw [w004207] at hpx
    push_cast at hpx ⊢
    linarith
  · intro hex w467552 w221876
    have hprim : IsPrimitiveRoot (w810138.ex (1 / ((2 * N ^ 2 : ℕ) : ℂ))) (2 * N ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)
      convert this using 1
      unfold w810138.ex
      congr 1
      ring
    haveI : NeZero (2 * N ^ 2) := ⟨by positivity⟩
    have w502670 : ∀ a m, ρ a m ∈ k := by
      intro a m
      obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one (hρ a m)
      rw [← hi]
      exact pow_mem hex i
    obtain ⟨w588463, hR1⟩ := w161836 k _ w467552
    obtain ⟨w669257, w887233⟩ := w161836 k _ w221876
    choose w525533 w169478 w300496 using hR1
    choose w269957 w336326 w202167 using w887233
    have w593010 : w816339 k ((s * F) • v510590 E θ (2 * w588913) p') := by
      apply w998844 k _ (w588463 * w669257)
      intro a
      refine ⟨∑ m, ρ a m * (w525533 (q a m).1 * w269957 (q a m).2), ?_, ?_⟩
      · exact sum_mem fun m _ => mul_mem (w502670 a m) (mul_mem (w169478 _) (w336326 _))
      · rw [w691744 a, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [w]
        rw [w300496, w202167]
        ring
    intro a a'
    have := w593010 a a'
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hsF] at this
    exact this

end w228282.w877848
