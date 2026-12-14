import P.M57712
import P.M78336
set_option autoImplicit false
noncomputable section

namespace w581521.w612598.Q
open Matrix Complex Filter Topology Asymptotics Metric w581521.w926680
open w692049 (v166931)
open W (v426578)
open w581521.w964983 (v930430 w595371 v376252 w731612)
open w581521.w964983.P (w902096 w963817 v834731 w893910 w006277 w350410 w054161)
open Z.w856118 (v905798)
variable {D : w063846} {x y : w295602 D.n ℝ} {c c' k : ℕ}
attribute [local irreducible] w687699 v974390 w964983.v376252 w063846.w825404

theorem w623496 (j : ℕ) : ∃ (m : ℕ) (g : Fin j → ℂ), 0 < m ∧ m ^ 2 ≤ 2 * (j + 1) ∧ ∀ i, ‖g i‖ ≤ 2 * m ∧ ∀ i', i ≠ i' → 1 ≤ ‖g i - g i'‖ := by
  have a := Nat.sqrt_le j
  have b := Nat.lt_succ_sqrt j
  have k : ∀ {u v : ℕ}, u ≠ v → (1 : ℝ) ≤ |(u : ℝ) - v| := fun n => by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Int.natCast_inj.ne.2 n))
  refine ⟨j.sqrt + 1, fun i => ⟨(i % (j.sqrt + 1) : ℕ), (i / (j.sqrt + 1) : ℕ)⟩, Nat.succ_pos _,
    by nlinarith [sq_nonneg ((j.sqrt : ℤ) - 1)], fun i => ⟨(norm_le_abs_re_add_abs_im _).trans ((add_le_add
      ((Nat.abs_cast _).trans_le (Nat.cast_le.2 (Nat.mod_lt _ (Nat.succ_pos _)).le)) ((Nat.abs_cast _).trans_le
        (Nat.cast_le.2 (Nat.div_le_of_le_mul (i.2.trans b).le)))).trans_eq (two_mul _).symm), fun i' n => ?_⟩⟩
  by_cases e : i.1 % (j.sqrt + 1) = i'.1 % (j.sqrt + 1)
  · exact le_trans (by exact k fun z => n (Fin.ext (Nat.ext_div_mod z e))) (abs_im_le_norm _)
  · exact le_trans (by exact k e) (abs_re_le_norm _)

variable (cn : w731612) (w193343 : w738794) (w130284 : v783488.w832119) (N : w536022 c D)
include cn w193343 w130284 N
theorem w004499 {β : (Fin (v426578 D) → ℂ) →L[ℂ] w295602 D.n ℂ} {χ} (hy : y ∈ D.X) (h : w926680.w151962 c' D 1 y β χ) {F : w295602 D.n ℝ → ℂ} (m : F ∈ D.w414667)
    {B : ℝ} (b : ∀ x ∈ D.X, W.w225675 D (k + 1) F x ≤ B) (o : v166931 D F y (k + 1)) {a : Fin (v426578 D) → ℂ} (ha : ‖a‖ < 1) :
    W.w225675 D (k + 1) F (χ a) ≤ B * (2 ^ c * ‖a‖) ^ (k + 1) := by
  obtain ⟨ch, -⟩ := w130284 D
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨G, mG, w659517⟩ : ∃ G ∈ w902096 D, ∀ x, G x = D.w825404 (w595371 D y) x ^ (k + 1) / √(v376252 D y ^ (k + 1)) :=
    ⟨_, (w902096 D).smul_mem ((w902096 D).pow_mem (w006277 cn _) _) _, fun _ => inv_mul_eq_div _ _⟩
  obtain ⟨φ, d, e⟩ := ((w193343 D y hy).1 _).1 ((w902096 D).mul_mem m mG).1
  have w125775 := fun a q => (h.pt a q).1.1
  have dl : ∀ a ∈ ball 0 1, v974390 D y (χ a) ≤ ‖a‖ ^ 2 := fun a q => by
    simpa only [h.w069986.1, zero_sub, norm_neg] using ((h.pt 0 (mem_ball_self one_pos)).2.2 a q).2
  have w962180 : ∀ x ∈ D.X, W.w225675 D (k + 1) F x = ‖F x * G x‖ * √(w687699 D x y ^ (k + 1)) := fun x q => by
    have := (w983254 (k := k + 1) cn w193343 (one_mem _) q hy).2
    rw [inv_one, v834731, v401834, show v930430 D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, mul_one] at this
    rw [← this, w659517, ← mul_assoc, ← norm_mul, mul_assoc, div_mul_div_cancel₀ (ofReal_ne_zero.2
      (Real.sqrt_pos.2 (pow_pos (g y hy).1 _)).ne'), div_self (pow_ne_zero _ ((w193343 D y hy).2.2.1 x q).2.1), mul_one, W.w225675]
  obtain ⟨s, s0, hs⟩ := v783488.w309628.w201113 (w711102 hy)
  have w254642 : (fun a => χ a - y) =O[𝓝 0] fun a : Fin (v426578 D) → ℂ => a - 0 := .of_bound √s⁻¹
    (mem_of_superset (ball_mem_nhds 0 one_pos) fun a q => (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (by
      rw [mul_pow, Real.sq_sqrt (by positivity), sub_zero, le_inv_mul_iff₀ s0]; exact (hs _).trans (w955612.symm.trans_le (dl a q))))
  have w130405 := (IsBigO.comp_tendsto (v232594 o (v511322 (w054161 ch mG.1 y hy))) (tendsto_nhdsWithin_iff.2
    ⟨tendsto_sub_nhds_zero_iff.1 (w254642.trans_tendsto (tendsto_sub_nhds_zero_iff.2 tendsto_id)),
      mem_of_superset (ball_mem_nhds 0 one_pos) w125775⟩)).trans (w254642.norm_norm.pow (k + 1))
  have z : F (χ 0) * G (χ 0) = 0 := w130405.eq_zero_imp.self_of_nhds (by simp)
  have := dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := fun a => F (χ a) * G (χ a)) (n := k) (R₂ := B * (2 ^ c) ^ (k + 1))
    ((d.comp β.differentiableOn fun a q => ⟨_, w125775 a q, (h.pt a q).2.1⟩).congr fun a q =>
      (e _ (w125775 a q)).trans (congrArg φ (h.pt a q).2.1)) (fun a q => by
      have r := N _ (w125775 a q) y hy
      rw [z, mem_closedBall_zero_iff]
      refine (le_mul_of_one_le_right (norm_nonneg _) ((one_le_pow₀ (n := k + 1) (r.2.2.1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg zero_le_one (w743723 hy)) (show _ ≤ 2 by
          linarith [dl a q, pow_le_one₀ (n := 2) (norm_nonneg a) (mem_ball_zero_iff.1 q).le]) c) r.1.le))).trans
        ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_right (w126858 r.1.le (N.v815630 (w125775 a q) hy))
          (by positivity))))).trans ?_
      rw [← mul_assoc, ← w962180 _ (w125775 a q)]
      exact mul_le_mul_of_nonneg_right (b _ (w125775 a q)) (by positivity))
    (by
      simp only [z, sub_zero (_ : ℂ)]
      exact w130405.trans_isLittleO ((isLittleO_pow_pow k.lt_succ_self).comp_tendsto (tendsto_norm_sub_self 0)))
    (mem_ball_zero_iff.2 ha)
  have q := w125775 a (mem_ball_zero_iff.2 ha)
  rw [z, dist_zero_right, dist_zero_right, div_one, mul_assoc, ← mul_pow] at this
  exact (w962180 _ q).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2
    (pow_le_one₀ (N _ q y hy).1.le (N.v815630 q hy)))).trans this)

theorem v930599 (c0 : 0 < c) (T : w445784 c' D) (c1 : 0 < c') {Γ : Subgroup (w473129 D.n)} (le : Γ ≤ D.w499190 3) {ι : Type} [Fintype ι]
    {P : ι → w295602 D.n ℝ} (hP : ∀ i, P i ∈ D.X) {δ : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1)
    (sep : ∀ i j, ∀ γ ∈ Γ, v974390 D (P i) (v089970 γ (P j)) < δ → i = j ∧ γ = 1) (w456038 : c * c' * 2 ≤ k)
    (w475049 : 2 * (c' * 2 ^ c') * c' ≤ (k / 4 : ℕ) * δ) : ∃ f : ι → w295602 D.n ℝ → ℂ, (∀ i, w209888.w212964 D Γ k (f i)) ∧ ∀ a : ι → ℂ,
      (∀ x ∈ D.X, W.w225675 D k (fun x => ∑ i, a i * f i x) x ≤ ‖a‖ * (c' * 2 ^ c')) ∧
        ∀ i, ‖a i‖ ≤ W.w225675 D k (fun x => ∑ i, a i * f i x) (P i) + ‖a‖ / 2 := by
  classical
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  replace T := fun R k s x a b c => T (ι × Γ) (fun q => v089970 q.2.1⁻¹ (P q.1)) δ R k s x a d0 d1 b c fun q =>
    ⟨w893910 (v905798 (inv_mem (le q.2.2))) (hP _), fun q' n => not_lt.1 fun l => by
      rw [← w268179 cn (v905798 (le q.2.2)), ← w963817, ← w963817, mul_inv_cancel, v834731] at l
      obtain ⟨a, b⟩ := sep _ _ _ (mul_mem q.2.2 (inv_mem q'.2.2)) l
      exact n (Prod.ext a (Subtype.ext (mul_inv_eq_one.1 b)))⟩
  have c2 : (1 : ℝ) ≤ c' := Nat.one_le_cast.2 c1
  have w971503 := one_le_mul_of_one_le_of_one_le c2 (one_le_pow₀ (n := c') one_le_two)
  have w484959 : c' ≤ k := le_trans (by nlinarith) w456038
  have w583709 : c' * (1 + 1 / (k * δ)) ^ c' ≤ c' * 2 ^ c' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by
    linarith [div_le_one_of_le₀ ((one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le one_le_two w971503) c2).trans
      (w475049.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (k.div_le_self 4)) d0.le))) (by positivity)]) _) (by positivity)
  refine ⟨_, fun i => w488423 cn w193343 w130284 N c0 le (hP i) w456038 ((summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
    T 0 (c' * 2) s _ w350410 le_rfl (by omega) fun _ _ => w743723 w350410).prod_factor i), fun a => ?_⟩
  let t := fun x (q : ι × Γ) => a q.1 * v401834 k (P q.1) q.2.1 x * (√(v376252 D x ^ k) : ℝ)
  have w408590 : ∀ x ∈ D.X, ∀ q, ‖t x q‖ = ‖a q.1‖ * √(w687699 D x (v089970 q.2.1⁻¹ (P q.1)) ^ k) := fun x m q => by
    rw [← (w983254 cn w193343 (le q.2.2) m (hP _)).2, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  have w320200 : ∀ x ∈ D.X, ∀ (R : ℝ) (s : Finset (ι × Γ)), 0 ≤ R → (∀ q ∈ s, R ≤ v974390 D x (v089970 q.2.1⁻¹ (P q.1))) →
      ∑ q ∈ s, ‖t x q‖ ≤ ‖a‖ * (c' * 2 ^ c' / (1 + R / c') ^ (k / 4)) := fun x m R s r l =>
    (Finset.sum_le_sum fun q _ => (w408590 x m q).trans_le (mul_le_mul_of_nonneg_right (norm_le_pi_norm a _)
      (Real.sqrt_nonneg _))).trans ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left ((T R k s x m r w484959 l).trans
        (div_le_div_of_nonneg_right w583709 (by positivity))) (norm_nonneg _)))
  have hs : ∀ x ∈ D.X, ∃ S, HasSum (t x) S ∧ W.w225675 D k (fun x => ∑ i, a i * ∑' γ : Γ, v401834 k (P i) γ.1 x) x = ‖S‖ := fun x m => by
    have := Summable.of_norm (summable_of_sum_le (fun _ => norm_nonneg _) fun s => w320200 x m 0 s le_rfl fun _ _ => w743723 m)
    refine ⟨_, this.hasSum, ?_⟩
    rw [this.tsum_prod, tsum_fintype]
    simp only [t, tsum_mul_right, tsum_mul_left, ← Finset.sum_mul, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), W.w225675]
  refine ⟨fun x m => ?_, fun i => ?_⟩
  · obtain ⟨S, h, e⟩ := hs x m
    exact e.trans_le (o097893 h fun s => (w320200 x m 0 s le_rfl fun _ _ => w743723 m).trans_eq (by simp))
  obtain ⟨S, h, e⟩ := hs _ (hP i)
  have r1 : ‖t (P i) (i, 1)‖ = ‖a i‖ := by
    have := (N _ (hP i) _ (hP i)).2.2.1
    rw [w944509, add_zero, one_pow, mul_one] at this
    rw [w408590 _ (hP i), OneMemClass.coe_one, inv_one, v834731, (N.v815630 (hP i) (hP i)).antisymm this, one_pow, Real.sqrt_one, mul_one]
  have := o097893 (B := ‖a‖ / 2) (hasSum_ite_sub_hasSum h (i, 1)) fun s => by
    rw [← Finset.sum_erase (a := (i, 1)) _ (by simp), Finset.sum_congr rfl fun q m => congrArg norm (if_neg (Finset.ne_of_mem_erase m))]
    refine (w320200 _ (hP i) δ _ d0.le fun q m => not_lt.1 fun l => ?_).trans ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_eq
      (mul_one_div _ _))
    · obtain ⟨a, b⟩ := sep _ _ _ (inv_mem q.2.2) l
      exact Finset.ne_of_mem_erase m (Prod.ext a.symm (Subtype.ext (inv_eq_one.1 b)))
    · rw [div_le_div_iff₀ (by positivity) two_pos, one_mul]
      refine le_trans ?_ (one_add_mul_le_pow (le_trans (by norm_num) (div_nonneg d0.le c'.cast_nonneg)) _)
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < c')).2 w475049, mul_div_assoc ((k / 4 : ℕ) : ℝ) δ c']
  rw [e, ← r1]
  linarith [norm_sub_norm_le (t (P i) (i, 1)) S, norm_sub_rev S (t (P i) (i, 1))]

omit N in
theorem w705449 (nu : w181703) (ta : w484133) (w562521 : w786125) : w644116 := fun n => by
  classical
  obtain ⟨c₀, p0, nu⟩ := nu n
  obtain ⟨c₁, p1, w562521⟩ := w562521 n
  obtain ⟨c₂, p2, ta⟩ := w344057 ta n
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2 ^ c₀ * (c₂ * 2 ^ c₂) := ⟨_, rfl⟩
  refine ⟨4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2 + 2, fun D Γ M Z Ξ l lv w278090 j k hk => ?_⟩
  have N : w536022 c₀ D := fun x a y b => let ⟨u1, w780697, w991243, u4, _⟩ := nu D l x a y b
    ⟨u1, w780697, w991243, ((w193343 D y b).2.2.1 x a).2.2.1, u4⟩
  have w125775 := fun y : Ξ => (w278090 y y.2).1
  have : ∀ y : Ξ, ∃ β χ, w926680.w151962 c₁ D 1 y.1 (d := v426578 D) β χ := fun y => by
    obtain ⟨d, -, e, h⟩ := w562521 D l 1 y ⟨⟨⟨by simp, by simp⟩, fun y q => by rwa [one_mulVec]⟩, mul_one _, one_mulVec _, w125775 y⟩
    obtain rfl := e rfl
    exact h
  choose β χ ch using this
  obtain ⟨m, g, m0, m1, hg⟩ := w623496 j
  have w450000 : (4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2) * ((Z + 2) ^ 2 * (j + 1)) ≤ k := by
    rw [pow_add, mul_assoc] at hk
    exact (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le).trans hk
  have w456038 : c₀ * c₂ * 2 ≤ k := (le_add_self.trans (Nat.le_mul_of_pos_right _ (by positivity))).trans w450000
  have w475049 : 256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) ≤ k / 4 := (Nat.le_div_iff_mul_le four_pos).2
    (le_trans (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ le_self_add)) w450000)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (lt_of_lt_of_le (by positivity) w456038)
  have c1 : (1 : ℝ) ≤ c₁ := Nat.one_le_cast.2 p1
  have w066881 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 m0
  have A1 := one_le_pow₀ (n := c₀) (one_le_two (α := ℝ))
  have w971503 := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 p2) (one_le_pow₀ (n := c₂) (one_le_two (α := ℝ)))
  replace hH : (H : ℝ) = 2 ^ c₀ * (c₂ * 2 ^ c₂) := by exact_mod_cast hH
  have w752523 : (0 : ℝ) ≤ Z := Z.cast_nonneg
  obtain ⟨ε, ε0, w936624⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * H * (Z + 2) * ε = 1 := ⟨_, by rw [hH]; positivity, mul_inv_cancel₀ (by rw [hH]; positivity)⟩
  have h1 : H * ε * (Z + 2) = 1 / 4 := by linarith
  have h2 : 2 ^ c₀ * ε ≤ H * ε := mul_le_mul_of_nonneg_right (hH ▸ le_mul_of_one_le_right (by positivity) w971503) ε0.le
  have h3 := le_mul_of_one_le_left ε0.le A1
  have h4 : H * ε ≤ 1 / 8 := by nlinarith
  let a : (Fin (v426578 D) → Fin j) → Fin (v426578 D) → ℂ := fun I l => (ε / (2 * m) : ℝ) • g (I l)
  have a1 : ∀ I, ‖a I‖ ≤ ε := fun I => (pi_norm_le_iff_of_nonneg ε0.le).2 fun l => (norm_smul _ _).trans_le (by
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (hg _).1 ε0.le)
  have a2 := fun I => mem_ball_zero_iff.2 ((a1 I).trans_lt (show ε < 1 by linarith))
  have w043532 := fun y I => ((ch y).pt _ (a2 I)).1.1
  have dl : ∀ y I, v974390 D y.1 (χ y (a I)) ≤ ε ^ 2 := fun y I => le_trans (by simpa only [(ch y).w069986.1, zero_sub, norm_neg] using
    (((ch y).pt 0 (mem_ball_self one_pos)).2.2 _ (a2 I)).2) (pow_le_pow_left₀ (norm_nonneg _) (a1 I) 2)
  have d1 : (ε / (2 * m)) ^ 2 / c₁ ≤ ε ^ 2 := (div_le_self (by positivity) c1).trans
    (pow_le_pow_left₀ (by positivity) (div_le_self ε0.le (by linarith)) 2)
  have e1 : ε ^ 2 ≤ 1 := pow_le_one₀ ε0.le (by linarith)
  let e := (Fintype.equivFinOfCardEq (α := Ξ × (Fin (v426578 D) → Fin j)) (n := Ξ.card * j ^ w293545 D.L D.y₀) (by simp)).symm
  obtain ⟨f, w357546, hf⟩ := v930599 cn w193343 w130284 N p0 (ta D l) p2 lv.2.2.2 (P := fun i => χ (e i).1 (a (e i).2)) (fun _ => w043532 _ _)
    (by positivity) (d1.trans e1) (fun i i' γ q l => by
      rw [← e.injective.eq_iff]
      generalize e i = u at l ⊢
      generalize e i' = u' at l ⊢
      obtain ⟨⟨y, I⟩, y', I'⟩ := u, u'
      have w109143 := v905798 (lv.2.2.2 q)
      have t1 := N.w697829 (z := v089970 γ y') (w125775 y) (w043532 y I) ((dl y I).trans e1)
      have t2 := N.w697829 (z := v089970 γ y') (w043532 y I) (w893910 w109143 (w043532 y' I')) (l.le.trans (d1.trans e1))
      rw [w268179 cn w109143, (N _ (w125775 y') _ (w043532 y' I')).2.2.2.1] at t2
      obtain ⟨rfl, z⟩ := (w278090 y y.2).2 y' y'.2 γ q (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (w955612.symm.trans_le <| show _ ≤ 10 * (H * ε) ^ 2 from
        calc _ ≤ 2 * (1 * 1 * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (1 * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := t1.trans (by
              simp only [one_mul]
              gcongr
              exacts [dl y I, t2.trans (by gcongr; exacts [l.le.trans d1, dl y' I'])])
          _ ≤ 2 * (2 ^ c₀ * 2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := by gcongr
          _ = 10 * (2 ^ c₀ * ε) ^ 2 := by ring
          _ ≤ _ := by gcongr) w752523) (by nlinarith [mul_le_mul h4 (show H * ε * Z ≤ 1 / 4 by linarith) (by positivity) (by norm_num)]))
      obtain rfl := Subtype.ext z
      refine ⟨Prod.ext rfl (funext fun r => by_contra fun n => l.not_ge ?_), rfl⟩
      rw [v834731, div_le_iff₀' (by positivity)]
      refine le_trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ (norm_le_pi_norm _ r)) 2) (((ch y').pt _ (a2 I)).2.2 _ (a2 I')).1
      rw [Pi.sub_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right (by positivity) ((hg _).2 _ n)) w456038 (by
      have u1 : (m : ℝ) ^ 2 ≤ 2 * (j + 1) := by exact_mod_cast m1
      have w780697 : c₂ * 2 ^ c₂ ≤ (H : ℝ) := hH ▸ le_mul_of_one_le_left (by positivity) A1
      rw [div_pow, div_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc _ = 8 * (c₂ * 2 ^ c₂) * c₂ * c₁ * m ^ 2 * (1 : ℝ) ^ 2 := by ring
        _ ≤ 8 * H * c₂ * c₁ * (2 * (j + 1)) * (4 * H * (Z + 2) * ε) ^ 2 := by rw [w936624]; gcongr
        _ = (256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) : ℕ) * ε ^ 2 := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 w475049) (by positivity))
  refine ⟨f, w357546, fun b o => norm_le_zero_iff.1 ?_⟩
  have := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖b‖ * (1 / 8) + ‖b‖ / 2)).2 fun i => ((hf b).2 i).trans (add_le_add
    ((w004499 cn w193343 w130284 N (w125775 _) (ch _) (w964983.P.w473002 _ fun i => (w902096 D).smul_mem (w357546 i).1 (b i)) (hf b).1 (o _ (e i).1.2)
      (mem_ball_zero_iff.1 (a2 _))).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (le_trans ?_ h4)
        (norm_nonneg _)))) le_rfl)
  · linarith [norm_nonneg b]
  have u := mul_le_mul_of_nonneg_left (a1 (e i).2) (zero_le_one.trans A1)
  exact (mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity) (by linarith) k.succ_ne_zero).trans u)
    (by positivity)).trans_eq (by rw [hH]; ring)

end w581521.w612598.Q
