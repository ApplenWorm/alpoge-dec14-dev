import P.M49571

set_option autoImplicit false
noncomputable section
namespace w228282.w205746
open Matrix Complex NumberField w810138 w810138.w645496
open w228282.w642562 (w958879 w851393 w022064 v510590 w109801)
open w230523 (v407895 w011396 v099498 w062698)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem v255247 (τ : w300491 g) (x y : w613553 g → ℝ) : v269580 τ x y = w062698 (-J (Fin g) ℤ) x (w645496.w309952 τ) y := by
  rw [v269580, w062698, add_comm, v407895, show (-J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = w994896.w093127 (-J (Fin g) ℤ) from rfl, map_neg, w994896.w879750,
    neg_mulVec, dotProduct_neg, w230523.w221971, ex, ofReal_div, ofReal_neg, ofReal_ofNat]
  rfl

theorem w924053 (M : ℕ) (τ : w300491 g) (y : w613553 g → ℝ) : v892529 M τ y = v510590 (-J (Fin g) ℤ) (w645496.w309952 τ) M y := funext fun c => by
  rw [v892529, v255247, v510590]
  congr 1

abbrev e721402 {R : Type} (x : w613553 g → R) (b n : Fin r → R) : w613553 (g + r) → R := Sum.elim x (Sum.elim b n) ∘ (w694113 g r).symm

theorem w090221 (x x' : w613553 g → ℤ) (b n b' n' : Fin r → ℤ) :
    e721402 x b n ⬝ᵥ J _ ℤ *ᵥ e721402 x' b' n' = x ⬝ᵥ J _ ℤ *ᵥ x' - b ⬝ᵥ n' + n ⬝ᵥ b' := by
  have : ∀ G (x y : w613553 G → ℤ), x ⬝ᵥ J _ ℤ *ᵥ y = ∑ i, x (.inr i) * y (.inl i) - ∑ i, x (.inl i) * y (.inr i) := fun G x y => by
    simp [J, dotProduct, mulVec, one_apply, sub_eq_neg_add]
  rw [this, this]
  simp [w694113, dotProduct, Fin.sum_univ_add]
  ring

theorem w892382 (w747348 : w971503) (N : ℕ) (n : Fin r → ℤ) (T : w300491 (g + r)) (hT : T ∈ w982834 g r) (j : ℤ) (x : w613553 g → ℤ)
    (b : Fin r → ℤ) : (v956908 T fun i => ((e721402 x b (j • -n) i : ℤ) : ℚ) / N) =
      w062698 (-J (Fin g) ℤ) (v099498 N x) (w645496.w309952 (v918804 T)) (((j : ℝ) / N) • w340883 T *ᵥ w011396 n) * (ex ((fun l => (j * n l / N : ℂ)) ⬝ᵥ
        w833695 T *ᵥ (fun l => (j * n l / N : ℂ)) / 2) * ex (1 / (2 * N ^ 2 : ℕ)) ^ (j * n ⬝ᵥ b)) := by
  convert ((w747348 g r).1 T hT).1 (fun i => x i / N) (fun i => b i / N) (fun l => j * n l / N) using 2
  · refine funext ((w694113 g r).surjective.forall.2 ?_)
    rintro (i | i | i) <;> simp [neg_div]
  · rw [v255247, ← mulVec_smul]
    congr 2 <;> ext i <;> simp [v099498, w011396]
    ring
  · rw [← w416358, ← w994896.w958366, dotProduct_add, add_div]
    congr 2
    · simp
    simp only [dotProduct, Finset.mul_sum, Finset.sum_div, Int.cast_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring

theorem w573338 {U : v460876 (g + r) ℤ} (row : ∀ j, U (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) (x b n) :
    ∃ x' b', U *ᵥ e721402 x b n = e721402 x' b' n :=
  ⟨fun i => (U *ᵥ e721402 x b n) (w694113 g r (.inl i)), fun i => (U *ᵥ e721402 x b n) (w694113 g r (.inr (.inl i))),
    funext ((w694113 g r).surjective.forall.2 (by
      rintro (i | i | i)
      · simp
      · simp
      · exact (congrArg (· ⬝ᵥ _) (row i)).trans ((single_dotProduct _ _ _).trans (by simp [w694113]))))⟩

theorem w137342 (U : v460876 (g + r) ℤ) (a i) : (w769232 U *ᵥ a) i = (U *ᵥ e721402 a 0 0) (w694113 g r (.inl i)) := by
  rcases i with i | i <;> simp [w769232, w694113, mulVec, dotProduct, Fin.sum_univ_add]

theorem w081401 (j : ℤ) (n : Fin r → ℤ) (x x' : w613553 g → ℤ) (b b') :
    e721402 (j • x' + x) (b + j • b') (j • -n) = e721402 x b 0 + j • e721402 x' b' (-n) :=
  funext ((w694113 g r).surjective.forall.2 (by rintro (i | i | i) <;> simp [add_comm]))

theorem w469839 (w747348 : w971503) {σ} {T T' : w300491 (g + r)} {u} (mk : w219914 σ T T' u) {N : ℕ} (w314287 : 0 < N) (n : Fin r → ℤ) :
    ∃ c, ∀ j : ℤ, ∃ s, ∀ a, σ (w062698 (-J (Fin g) ℤ) (v099498 N a) (w645496.w309952 (v918804 T)) (((j : ℝ) / N) • w340883 T *ᵥ w011396 n)) =
      s * w062698 (-J (Fin g) ℤ) (v099498 N (w769232 (u (2 * N ^ 2)) *ᵥ a)) (w645496.w309952 (v918804 T')) (((j : ℝ) / N) • (w340883 T' *ᵥ w011396 n + w011396 c)) := by
  obtain ⟨κ, -, h⟩ := mk.val
  replace h := h N _ (by positivity) dvd_rfl
  obtain ⟨k, -, hk⟩ := mk.mul (2 * N ^ 2) (by positivity)
  obtain ⟨m, hm⟩ := w230523.w343131.1 hk
  have row := mk.row (2 * N ^ 2)
  have src := mk.src
  have tgt := mk.tgt
  generalize u (2 * N ^ 2) = U at h hm hk row ⊢
  have e0 := w573338 row
  clear mk hk row
  obtain ⟨c, s, hc⟩ := e0 0 0 (-n)
  have w419095 := w892382 (g := g) w747348 N n
  refine ⟨c, fun j => ⟨?s, fun a => ?_⟩⟩
  swap
  obtain ⟨x, b, ha⟩ := e0 a 0 0
  obtain rfl : w769232 U *ᵥ a = x := funext fun i => (w137342 U a i).trans (by simp [ha])
  have o := w090221 (w769232 U *ᵥ a) c b 0 s (-n)
  rw [← ha, ← hc, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hm, add_mulVec, smul_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, w090221] at o
  simp only [mulVec_zero, dotProduct_zero, zero_dotProduct, sub_zero, add_zero, smul_zero, zero_add, dotProduct_neg,
    smul_eq_mul] at o
  have l := w081401 (g := g) j n
  have := h (e721402 (j • 0 + a) (0 + j • 0) (j • -n))
  have z := w922891 (n := 2 * N ^ 2) (by positivity)
  have e := congrFun (w883849 (E := -J (Fin g) ℤ) (v099498 N (j • c)) (v099498 N (w769232 U *ᵥ a)) (w645496.w309952 (v918804 T')))
    (((j : ℝ) / N) • w340883 T' *ᵥ w011396 n)
  rw [w062698, ← w989142, w645496.w217820, Pi.smul_apply, smul_eq_mul, show w769232 U *ᵥ a ⬝ᵥ (-J (Fin g) ℤ) *ᵥ j • c = j * n ⬝ᵥ b +
    (2 * N ^ 2 : ℕ) * -(j * e721402 a 0 0 ⬝ᵥ m *ᵥ e721402 0 0 (-n)) by
      rw [neg_mulVec, mulVec_smul, dotProduct_neg, dotProduct_smul, dotProduct_comm n, smul_eq_mul]
      linear_combination j * o, zpow_add₀ (w994896.w714227 _), _root_.zpow_mul _ (_ : ℕ), zpow_natCast, z.pow_eq_one,
    _root_.one_zpow, mul_one] at e
  rw [w419095 T src, l, mulVec_add, mulVec_smul, ha, hc, ← l, w419095 T' tgt, smul_zero, zero_add, map_mul,
    ← eq_div_iff ((map_ne_zero σ).2 (mul_ne_zero (w994896.w714227 _) (zpow_ne_zero _ (w994896.w714227 _)))), dotProduct_add n b,
    mul_add, zpow_add₀ (w994896.w714227 _), mul_left_comm (ex _), ← mul_assoc (w062698 _ _ _ _), mul_comm (w062698 _ _ _ _), ← e,
    mul_right_comm, ← mul_assoc, ← div_mul_eq_mul_div] at this
  rw [this, smul_add, show ((j : ℝ) / N) • w011396 c = v099498 N (j • c) from funext fun i => by simp [v099498, w011396]; ring]

open IntermediateField in
theorem w231087 (k : w642562.w870640) [FiniteDimensional ℚ k] {n : ℕ} (h : 0 < n) : ∃ k' : w642562.w870640, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    ex (1 / n) ∈ k' ∧ Module.finrank ℚ k' ≤ n * Module.finrank ℚ k := by
  have z := w922891 h
  have w174531 : IsIntegral ℚ _ := (z.isIntegral h).tower_top
  have := adjoin.finiteDimensional w174531
  refine ⟨ℚ⟮ex (1 / n)⟯ ⊔ k, inferInstance, le_sup_right, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ ?_)⟩
  rw [adjoin.finrank w174531, ← Polynomial.cyclotomic_eq_minpoly_rat z h, Polynomial.natDegree_cyclotomic]
  exact Nat.totient_le _

theorem w624824 : w861625 := by
  intro ⟨f, _, _, w222759, _, b, w670872⟩ g
  have d := w873806 f
  obtain ⟨M₀, p, h⟩ := w258983 (f.w587991 g 1 one_pos) (w457809 f.w587991 f.w125240 f.w458759 f.hL2 d g)
  refine ⟨M₀, p, fun M hM w069117 => ?_⟩
  obtain ⟨⟨-, 𝒯, B⟩, g2⟩ := h (M ^ 2) (by positivity) (w069117.pow two_ne_zero)
  obtain ⟨⟨w258653, -⟩, g1⟩ := h M hM w069117
  obtain ⟨C, w748634⟩ := T.w748634 f.hL2 d (w230523.v414535 w230523.w468026) g _ _ 𝒯 B (by positivity)
  refine ⟨8 * (M ^ 2) ^ 2 * C, fun τ k hk => ?_⟩
  have := hk.2.1
  obtain ⟨k₀, _, le, hz, d0⟩ := w231087 k (n := 8 * (M ^ 2) ^ 2) (by positivity)
  obtain ⟨k₁, h1, d1⟩ := w748634 τ k₀ {τ} inferInstance (by exact_mod_cast hz) fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk fun a ha => hσ a (le ha)
    exact ⟨τ, u, 1, mk, Finset.mem_singleton.2 (((f.hL2 g).1 _ _).trans ((congrArg (w913766 · τ) w230523.w086039).trans
      ((f.hL2 g).2.2.1 τ).1))⟩
  have := h1.2.1
  refine ⟨k ⊔ k₁, inferInstance, le_sup_left, (IntermediateField.finrank_sup_le _ _).trans ((Nat.mul_le_mul_left _
    (d1.trans (Nat.mul_le_mul_right _ d0))).trans_eq (by simp; ring)), fun r v k' le w573381 σ hσ N w314287 n => ?_⟩
  obtain ⟨u₀, mk₀, u1⟩ := g2 τ k₁ σ h1 fun a ha => hσ a (le (le_sup_right (a := k) ha))
  obtain ⟨m1, e1, e2, -⟩ := (w222759.2.2.1 g r).2.1 τ hk.1 v 0 isSymm_zero
  obtain ⟨T', u, mk, w694113, w033666, -⟩ := w670872.1 g r σ _ τ u₀ m1 (e1.symm ▸ mk₀) 1 one_pos
  have H := fun N w314287 n => w469839 b.2.1 mk (N := N) w314287 n
  simp only [e1, e2, w694113, w033666] at H
  obtain ⟨w459039, w367924, -⟩ := b.1 g M hM (Dvd.dvd.trans ⟨2, rfl⟩ w258653) τ hk.1
  have : ∀ j, ∃ l : w613553 g → ℤ, (w340883 T')ᵀ j = vᵀ j + w011396 l := fun j => by
    obtain ⟨c, h⟩ := H M hM (Pi.single j 1)
    obtain ⟨s, h⟩ := h M
    have e : ∀ v : w228282.w772616 g r ℝ, v *ᵥ w011396 (Pi.single j 1) = vᵀ j := fun v => funext fun i => by
      simp [mulVec, dotProduct, w011396, Pi.single_apply]
    rw [e, e, Int.cast_natCast, div_self (by positivity), one_smul, one_smul] at h
    replace h : ∀ a, σ (v892529 M τ (vᵀ j) a) = s * v892529 M τ ((w340883 T')ᵀ j + w011396 c) a := fun a => by
      obtain ⟨m, hm⟩ := w230523.w343131.1 u1
      rw [w924053, w924053, v510590, v510590, h, w601184 ((d g).2 τ hk.1).1 hM]
      ext i
      rw [hm, add_mulVec, smul_mulVec, one_mulVec, w230523.v040221, w230523.v040221, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
    obtain ⟨a, n0⟩ := Function.ne_iff.1 (w459039 (vᵀ j))
    have n1 := (map_ne_zero σ).2 n0
    obtain ⟨l, hl⟩ := w367924 ((w340883 T')ᵀ j + w011396 c) (vᵀ j) ⟨s * v892529 M τ (vᵀ j) a / σ (v892529 M τ (vᵀ j) a),
      div_ne_zero (mul_ne_zero (left_ne_zero_of_mul (h a ▸ n1)) n0) n1, funext fun i => by
        have := hσ _ (w573381 j i a)
        rw [← w924053, map_div₀, h i, div_eq_div_iff n1 n0] at this
        rw [Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination -this⟩
    exact ⟨-(c + M • l), funext fun i => by rw [hl]; simp [w011396]⟩
  choose l hl using this
  obtain ⟨c, h⟩ := H N w314287 n
  refine ⟨_, (of l)ᵀ *ᵥ n + c, ?_, fun a b => by
    simpa only [w228282.w221971, w230523.w221971, ofReal_div, ofReal_ofNat] using (w731638 f.w590891 f.w850027 d g σ τ u₀ N mk₀ w314287).1.2 a b⟩
  convert h using 7
  ext i
  simp [mulVec, dotProduct, w011396, show ∀ j, w340883 T' i j = v i j + l j i from fun j => congrFun (hl j) i, add_mul,
    Finset.sum_add_distrib, add_assoc]

end w228282.w205746
