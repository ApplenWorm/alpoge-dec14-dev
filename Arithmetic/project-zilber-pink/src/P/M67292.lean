import P.M50531

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.M
open RealInnerProductSpace W
section
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem w477526 {U V C : Submodule ℝ H} (hC : IsClosed (C : Set H)) (a : C ≤ U) (b : C ≤ V) {ε : ℝ} (h : w737272 U V ε) :
    w737272 (U ⊓ Cᗮ) (V ⊓ Cᗮ) ε := fun p hp q hq o => h p hp.1 q hq.1 fun y hy => by
  obtain ⟨P, hP⟩ := split C hC
  have := o (y - P y) ⟨⟨sub_mem hy.1 (a (hP y).1), (hP y).2⟩, sub_mem hy.2 (b (hP y).1), (hP y).2⟩
  rwa [inner_sub_left, hp.2 _ (hP y).1, sub_zero] at this
omit [CompleteSpace H] in
theorem v791119 {Y C : Submodule ℝ H} (c : C ≤ Y) {u₀ a p : H} (u : u₀ ∈ C) (h : a - u₀ ∈ Cᗮ) (hp : p ∈ Y ∧ a - p ∈ Yᗮ) :
    p - u₀ ∈ Y ⊓ Cᗮ ∧ ∀ k : ℝ, 0 ≤ k → ⟪p - u₀, a - u₀⟫ ^ 2 ≤ k * (‖p - u₀‖ ^ 2 * ‖a - u₀‖ ^ 2) → ‖p - u₀‖ ^ 2 ≤ k * ‖a - u₀‖ ^ 2 := by
  have m := sub_mem hp.1 (c u)
  refine ⟨⟨m, by simpa using sub_mem h (Submodule.orthogonal_le c hp.2)⟩, fun k w450000 e => ?_⟩
  rw [show ⟪p - u₀, a - u₀⟫ = ‖p - u₀‖ ^ 2 by
    rw [← sub_add_sub_cancel a p u₀, inner_add_right, hp.2 _ m, zero_add, real_inner_self_eq_norm_sq]] at e
  exact (sq_nonneg ‖p - u₀‖).eq_or_lt.elim (fun z => z.ge.trans (by positivity)) fun z => le_of_mul_le_mul_left (by nlinarith) z
variable [Group G] [DistribMulAction G H] [SMulCommClass G ℝ H] (hG : ∀ (g : G) (u v : H), ⟪g • u, g • v⟫ = ⟪u, v⟫)
include hG
theorem v180813 (A : Subgroup G) {Y : Submodule ℝ H} (hY : ∀ y, y ∈ Y ↔ ∀ a ∈ A, a • y = y) {v w p : H} (hp : p ∈ Y ∧ w - p ∈ Yᗮ)
    (h : ∀ a ∈ A, ⟪a • w, v⟫ = 0) : ⟪p, v⟫ = 0 := by
  obtain ⟨S, cl, mem⟩ : ∃ S : Submodule ℝ H, IsClosed (S : Set H) ∧ ∀ u, u ∈ S ↔ ∀ a ∈ A, ⟪a • u, v⟫ = 0 :=
    ⟨⨅ a : A, (ℝ ∙ (a.1⁻¹ • v))ᗮ, by rw [Submodule.coe_iInf]; exact isClosed_iInter fun a => Submodule.isClosed_orthogonal _, fun u => by
      simp only [Submodule.mem_iInf, Submodule.mem_orthogonal_singleton_iff_inner_left, Subtype.forall]
      exact forall₂_congr fun a _ => by rw [← hG a, smul_inv_smul]⟩
  obtain ⟨Q, hQ⟩ := split S cl
  have st : ∀ a ∈ A, ∀ u ∈ S, a • u ∈ S := fun a m u hu => (mem _).2 fun b n => mul_smul b a u ▸ (mem u).1 hu _ (mul_mem n m)
  have f : Q p ∈ Y := (hY _).2 fun a m => w640866 hG (st a m) (st _ (inv_mem m)) ((hY p).1 hp.1 a m) (hQ p)
  have e1 := hp.2 _ (sub_mem hp.1 f)
  have e2 := (hQ p).2 _ ((mem w).2 h)
  have w694113 := (hQ p).2 _ (hQ p).1
  rw [real_inner_comm, inner_sub_left] at e1
  rw [sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 (show ⟪p - Q p, p - Q p⟫ = 0 by rw [inner_sub_left]; linarith))]
  simpa using (mem _).1 (hQ p).1 1 (one_mem A)
end

theorem w938749 : w250492 := by
  intro G _ R x z r j u v u₀ hr w256766 h w085608 o lt
  letI : DistribMulAction G R.H :=
    { smul := fun g v => R.π g v
      one_smul := fun v => by change R.π 1 v = v; simp
      mul_smul := fun a b v => by change R.π (a * b) v = R.π a (R.π b v); rw [map_mul]; rfl
      smul_zero := fun g => map_zero (R.π g)
      smul_add := fun g => map_add (R.π g) }
  haveI : SMulCommClass G ℝ R.H := ⟨fun g c v => map_smul (R.π g) c v⟩
  have hG : ∀ (g : G) (u v : R.H), ⟪g • u, g • v⟫ = ⟪u, v⟫ := fun g => (R.π g).inner_map_map
  have cl := fun i => w192059 hG (x i)
  obtain ⟨C, w591178, w922812⟩ : ∃ C : Submodule ℝ R.H, IsClosed (C : Set R.H) ∧ ∀ w, w ∈ C ↔ ∀ i, w ∈ v817048 R.H (x i) :=
    ⟨⨅ i, v817048 R.H (x i), by rw [Submodule.coe_iInf]; exact isClosed_iInter cl, fun w => Submodule.mem_iInf _⟩
  have le : ∀ i, C ≤ v817048 R.H (x i) := fun i w m => (w922812 w).1 m i
  have cs := fun i => w477526 w591178 (le i) (le (i + 1)) (w930436 hG hr (h i).1 (h i).2.1 (h i).2.2.1 (h i).2.2.2 (ε := 1 / 4) (by norm_num) (by
    have : (16 : ℝ) ≤ r := by exact_mod_cast w256766
    norm_num; linarith))
  have c' : ∀ i, IsClosed ((v817048 R.H (x i) ⊓ Cᗮ : Submodule ℝ R.H) : Set R.H) := fun i => (cl i).inter C.isClosed_orthogonal
  have w464246 : ∀ a ∈ (v817048 R.H (x 0) ⊓ v817048 R.H (x 1)) ⊓ Cᗮ, ∀ b ∈ v817048 R.H (x 2) ⊓ Cᗮ, ⟪a, b⟫ ^ 2 ≤ 2⁻¹ * (‖a‖ ^ 2 * ‖b‖ ^ 2) :=
    fun a m b n => (w779332 (c' 0) (c' 1) (c' 2) (by norm_num) (by norm_num) (cs 0) (cs 1) (cs 2) (fun w a b c =>
      inner_self_eq_zero.1 (a.2 w ((w922812 w).2 fun i => by fin_cases i; exacts [a.1, b.1, c.1]))) ⟨m.1.1, m.2⟩ ⟨m.1.2, m.2⟩ n).trans_eq
      (by norm_num)
  obtain ⟨P, hP⟩ := split (v817048 R.H (x 0) ⊓ v817048 R.H (x 1)) ((cl 0).inter (cl 1))
  obtain ⟨Q, hQ⟩ := split _ (cl 2)
  have u0 : u₀ ∈ C := (w922812 _).2 fun i => w085608 _ ⟨i, rfl⟩
  have d0 : u - u₀ ∈ Cᗮ := (Submodule.mem_orthogonal' _ _).2 fun w m => o w (Set.forall_mem_range.2 ((w922812 w).1 m))
  have st : ∀ a (k : ℝ), 0 ≤ k → a - u₀ ∈ Cᗮ → (∀ b ∈ (v817048 R.H (x 0) ⊓ v817048 R.H (x 1)) ⊓ Cᗮ, ⟪b, a - u₀⟫ ^ 2 ≤ k * (‖b‖ ^ 2 * ‖a - u₀‖ ^ 2)) →
      Q (P a) - u₀ ∈ v817048 R.H (x 2) ⊓ Cᗮ ∧ ‖Q (P a) - u₀‖ ^ 2 ≤ 2⁻¹ * (k * ‖a - u₀‖ ^ 2) := fun a k w450000 m e => by
    obtain ⟨s1, s2⟩ := v791119 (le_inf (le 0) (le 1)) u0 m (hP a)
    obtain ⟨w624511, w886459⟩ := v791119 (le 2) u0 s1.2 (hQ (P a))
    have := w886459 2⁻¹ (by norm_num) (by rw [real_inner_comm, mul_comm (‖_‖ ^ 2)]; exact w464246 _ s1 _ w624511)
    exact ⟨w624511, by linarith [s2 k w450000 (e _ s1)]⟩
  have w236842 : ∀ n, (fun a => Q (P a))^[n + 1] u - u₀ ∈ v817048 R.H (x 2) ⊓ Cᗮ ∧ (2 ^ n * ‖(fun a => Q (P a))^[n + 1] u - u₀‖) ^ 2 ≤ ‖u‖ ^ 2 :=
    fun n => by
    induction n with
    | zero =>
      have e := norm_add_sq_real (u - u₀) u₀
      rw [sub_add_cancel, o u₀ w085608] at e
      refine (st u 1 zero_le_one d0 fun b _ => ?_).imp_right fun h => ?_
      · rw [one_mul, ← mul_pow]; exact sq_le_sq.2 ((abs_real_inner_le_norm _ _).trans (le_abs_self _))
      · rw [pow_zero, one_mul]; exact h.trans (by nlinarith [sq_nonneg ‖u₀‖, sq_nonneg ‖u - u₀‖])
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine (st _ 2⁻¹ (by norm_num) ih.1.2 fun b m => w464246 b m _ ih.1).imp_right fun h => le_trans ?_ ih.2
      rw [pow_succ 2 n]
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ((2 : ℝ) ^ n))]
  have wd : ∀ n v, (∀ s : List (G × G), s.length = n → (∀ p ∈ s, p.1 ∈ Subgroup.zpowers (x 2) ∧ p.2 ∈ Subgroup.closure {x 0, x 1}) →
      ⟪(s.map fun p => p.1 * p.2).prod • u, v⟫ = 0) → ⟪(fun a => Q (P a))^[n] u, v⟫ = 0 := fun n => by
    induction n with
    | zero => exact fun v H => by simpa using H [] rfl (by simp)
    | succ n ih =>
      intro v H
      rw [Function.iterate_succ_apply']
      refine v180813 hG (Subgroup.zpowers (x 2)) (fun y => (Subgroup.zpowers_le (H := MulAction.stabilizer G y)).symm) (hQ _) fun a w845128 => ?_
      rw [← hG a⁻¹, inv_smul_smul]
      refine v180813 hG (Subgroup.closure {x 0, x 1}) (fun y => ((Subgroup.closure_le (MulAction.stabilizer G y)).trans
        Set.pair_subset_iff).symm) (hP _) fun b w841755 => ?_
      rw [← hG b⁻¹, inv_smul_smul]
      refine ih _ fun s l ms => ?_
      rw [← hG b, smul_inv_smul, ← hG a, smul_inv_smul, ← mul_smul, ← mul_smul]
      exact H ((a, b) :: s) (congrArg Nat.succ l) (List.forall_mem_cons.2 ⟨⟨w845128, w841755⟩, ms⟩)
  by_contra! H
  have e := abs_real_inner_le_norm ((fun a => Q (P a))^[j + 1] u - u₀) v
  rw [inner_sub_left, wd _ v H, zero_sub, abs_neg] at e
  have b := mul_le_mul_of_nonneg_right (abs_le_of_sq_le_sq' (w236842 j).2 (norm_nonneg u)).2 (norm_nonneg v)
  nlinarith [mul_le_mul_of_nonneg_left e (show (0 : ℝ) ≤ 2 ^ j by positivity)]

end w581521.w926680.M
