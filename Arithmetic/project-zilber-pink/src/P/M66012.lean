import P.M77903
import P.M38721
import P.M32929
import P.M48563
import P.M75789
import P.M58304
import P.M63070

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w422978
open w581521 Matrix MvPolynomial Filter Topology
open w581521.N.w082629 (v152324 w808087 w499379)
variable {n q a a' c : ℕ}

theorem w510753 {P : w290106 n a} {Q : w290106 n a'} (h : ∀ u, ∃ u', Q *ᵥ u' = P *ᵥ u) {Y : w290106 c n} (e : Y * Q = 0) : Y * P = 0 :=
  Matrix.ext_of_mulVec_single fun i => by
    obtain ⟨u, k⟩ := h (Pi.single i 1)
    rw [← mulVec_mulVec, ← k, mulVec_mulVec, e, zero_mulVec, zero_mulVec]
theorem v224196 {κ P P' Q v : w892880 n} {Y : w290106 n a} {Y' : w290106 n a'} (u : κ.det ≠ 0) (e : κ * P = P'ᵀ * κ)
    (h1 : ∀ Z : w892880 n, Z * Q = 0 ↔ Z * Y = 0) (h2 : ∀ Z : w290106 a n, Z * P' = 0 ↔ Z * Y' = 0) : (κ * v * Y)ᵀ * Y' = 0 ↔ P * v * Q = 0 := by
  have k : ((κ * v * Y)ᵀ * P')ᵀ = κ * (P * v * Y) := by
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← e]
    simp only [Matrix.mul_assoc]
  rw [h1, ← h2, ← transpose_eq_zero, k]
  exact ⟨fun h => by rw [← nonsing_inv_mul_cancel_left κ (P * v * Y) u.isUnit, h, Matrix.mul_zero], fun h => by rw [h, Matrix.mul_zero]⟩
theorem v957874 (κ : w892880 n) (S : w290106 q a) (i : Fin n) (j : Fin a) : ∃ P : MvPolynomial (Fin n × Fin q) ℂ, P.IsHomogeneous 1 ∧
    ∀ G : w290106 n q, eval (fun p => G p.1 p.2) P = (κ * (G * S)) i j :=
  ⟨∑ p, C (κ i p.1 * S p.2 j) * X p, IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _, fun G => by
    simp only [map_sum, map_mul, eval_C, eval_X, mul_apply, Finset.mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring⟩
theorem w747341 (κ : w892880 n) (S : w290106 q a) (S' : w290106 q a') : ∃ k : Fin a × Fin a' → Fin n × Fin n → MvPolynomial (Fin n × Fin q) ℂ,
    (∀ l p, (k l p).totalDegree ≤ 2) ∧ ∀ (G : w290106 n q) d, (∀ l, ∑ p, d p * eval (fun r => G r.1 r.2) (k l p) = 0) ↔
      (κ * v152324 d * (G * S))ᵀ * (G * S') = 0 := by
  choose P p1 p2 using v957874 (1 : w892880 n) S
  choose Q w087246 w105579 using v957874 κᵀ S'
  refine ⟨fun l p => P p.2 l.1 * Q p.1 l.2, fun l p => ((p1 _ _).mul (w087246 _ _)).totalDegree_le, fun G d => ?_⟩
  rw [← Matrix.ext_iff, Prod.forall, transpose_mul, transpose_mul κ, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [map_mul, p2, w105579, Matrix.one_mul]
  generalize κᵀ * (G * S') = W
  generalize G * S = Y
  refine forall₂_congr fun i j => Eq.congr ?_ rfl
  simp only [mul_apply, transpose_apply, Finset.mul_sum, Fintype.sum_prod_type, v152324, of_apply]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
theorem v959090 (D : w063846) (S₀ : w892880 q) (S₁ : w290106 q D.n) : ∃ k : (Fin q × Fin D.n) ⊕ Fin D.n × Fin q → Fin D.n × Fin D.n →
    MvPolynomial (Fin D.n × Fin q) ℂ, (∀ l p, (k l p).totalDegree ≤ 2) ∧ ∀ y ∈ D.X, ∀ G, w559729 D S₀ S₁ y G → ∀ d,
      (∀ l, ∑ p, d p * eval (fun r => G r.1 r.2) (k l p) = 0) ↔ D.w746031 (v152324 d) y := by
  obtain ⟨⟨k, w456038, w475049⟩, k', w303567, w824431⟩ := And.intro (w747341 (w825663 D.L ℂ) S₀ S₁) (w747341 (w825663 D.L ℂ) S₁ S₀)
  refine ⟨Sum.elim k k', Sum.rec w456038 w303567, fun y h G f d => Sum.forall.trans ?_⟩
  have mm : D.pm y * D.pm y = D.pm y := N.w019269.w638569 (N.w019269.w778835 h)
  have w446746 : D.v132842 y * D.v132842 y = D.v132842 y := N.w019269.w127223 (N.w019269.w144235 (N.w019269.w778835 h))
  have t : (D.pm y)ᵀ * w825663 D.L ℂ = w825663 D.L ℂ * D.v132842 y := N.w019269.w518331 _
  have t' := congrArg transpose t
  rw [transpose_mul, transpose_mul, transpose_transpose, L.w804354] at t'
  have w575353 : ∀ {c} (Z : w290106 c D.n), Z * (1 - D.pm y) = 0 ↔ Z * (G * S₀) = 0 := fun Z =>
    ⟨w510753 fun u => ⟨(G * S₀) *ᵥ u, by rw [sub_mulVec, one_mulVec, (f.2.2 _).2 ⟨u, rfl⟩, sub_zero]⟩,
      w510753 fun u => (f.2.2 _).1 (by rw [mulVec_mulVec, mul_sub, mul_one, mm, sub_self, zero_mulVec])⟩
  have r1 : ∀ {c} (Z : w290106 c D.n), Z * D.v132842 y = 0 ↔ Z * (G * S₁) = 0 := fun Z =>
    ⟨w510753 fun u => ⟨_, (f.2.1 _).2 ⟨u, rfl⟩⟩, w510753 fun u => (f.2.1 _).1 (by rw [mulVec_mulVec, w446746])⟩
  exact and_congr ((w475049 G d).trans (v224196 (L.w084195 D.mem) t' w575353 r1)) ((w824431 G d).trans (v224196 (L.w084195 D.mem)
    (by rw [transpose_sub, transpose_one, mul_sub, sub_mul, t, mul_one, one_mul]) r1 w575353))
theorem w284523 (k x : ℕ) : w731930 k x = w299695.w731930 k x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (2 ^ ·) ih
theorem v952775 {b : ℕ} (δ e : ℕ) (B : w524132 b) (h : n ≤ b) : ∃ x, n * n + b ≤ x ∧ 2 * (δ * b) ≤ x ∧ 1 + 2 * b + (1 + 2 * b) ≤ x ∧ e ≤ x ∧
    w920401.w731930 (n * n + 14 + 11) x ≤ w731930 (n ^ 2 + 40) (δ + e + b) := by
  obtain ⟨x, hx⟩ : ∃ x, δ + e + b = x := ⟨_, rfl⟩
  have w747348 : 65536 ≤ b := B
  have h1 := Nat.mul_le_mul (show n ≤ x by omega) (show n ≤ x by omega)
  have h2 := Nat.mul_le_mul (show δ ≤ x by omega) (show b ≤ x by omega)
  have h3 := Nat.mul_le_mul_right x (show 4 ≤ x by omega)
  have h4 : w299695.Le 2 x (2 * (x * x)) := .mul .v952775 (.mul (.v570375 le_rfl) (.v570375 le_rfl))
  refine ⟨2 * (x * x), by omega, by omega, by omega, by omega, ?_⟩
  rw [hx, w284523, ← w299695.w284523, sq]
  exact ((w299695.w566885 _ (h4 (show 65536 ≤ x by omega))).trans (w299695.w506559 _ 2 x).le).trans (w299695.w249048 (by omega) x)

theorem w206821 (w055909 : w299695.w844193) (w364621 : w510821.w549130) : w171515 := by
  classical
  rintro D κ _ θ M b a m q y T g ι G S₀ S₁ B hn w443008 w412269 aG hz ⟨J, _, _, L, K, ζ, c1, c2, w915672, w905775, w383179, w550517⟩ δ e _ he ⟨𝒢, w979360, rfl⟩ Y S v hT hS hc
  have al := w920401.A.w356135
  obtain ⟨F, f1, f2⟩ := w299695.C.w446852 𝒢
  obtain ⟨k, w456038, w475049⟩ := v959090 D S₀ S₁
  obtain ⟨x, x1, w838305, w862646, w023185, w330657⟩ := v952775 δ e B hn
  have cd : Fintype.card (Fin D.n × Fin D.n) = D.n * D.n := by rw [Fintype.card_prod, Fintype.card_fin]
  have w279451 : ∀ t, ζ t ∈ w720778 a := fun t => w383179.le ⟨t, rfl⟩
  have w582664 : w720778 a ⊆ w229600 1 a := fun z h j => lt_trans (by norm_num) (h j).2
  have op : IsOpen (w720778 a) := by
    rw [w720778, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt continuous_const (by fun_prop))
  choose r w303567 w824431 using fun P : F => (w979360 P.1 (f1 P.2)).1
  have w470490 : ∀ z ∈ w720778 a, (∀ P : F, eval (fun i => g z (ι i)) P.1 = 0) ↔ ∀ P ∈ 𝒢, eval (θ (y z)) P = 0 := fun z h => by
    obtain ⟨s, s0, u⟩ := (hz z h).1
    have : ∀ P : F, eval (θ (y z)) P.1 = 0 ↔ eval (fun i => g z (ι i)) P.1 = 0 := fun P => by
      rw [show θ (y z) = _ from funext u, w299695.C.w145791 (w824431 P), mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]
    exact ⟨fun w => f2 _ fun P => (this P).2 (w P), fun w P => (this P).1 (w _ (f1 P.2))⟩
  have w374330 := fun z h => w475049 _ (w443008.2.1 (w582664 h)) _ (hz z h).2.1
  choose! tt ht using fun p hp => show ∃ t, y (ζ t) = p from let ⟨_, u, w⟩ := (hS p hp).2.1; let ⟨t, o⟩ := w383179.ge u; ⟨t, (congrArg y o).trans w⟩
  obtain ⟨_, a1, _, a2, d, η, h1, h2, h3, h4, h5, w911673, h7⟩ := w299695.C.v655071 (φ := fun (P : F) z => eval (fun i => g z (ι i)) P.1)
    (cf := fun l p z => eval (fun r : Fin D.n × Fin q => G z r.1 r.2) (k l p)) w299695.C.w925138 al w364621 K w915672 w905775
    (fun P t => (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 (w412269 _ (w279451 t)) (ι i)))
    (fun l p t => (AnalyticOnNhd.eval_mvPolynomial (k l p) _ trivial).comp (analyticAt_pi_iff.2 fun r => aG r.1 r.2 _ (w279451 t)))
    (u := ∑ P : F, fun t => ‖eval (fun i => g (ζ t) (ι i)) P.1‖ ^ 2) (sum_mem fun P _ => (al.1 J L 0 _).1 x w838305
      ((w055909 J L _ 0 _ 0).2.2.1 ((w055909 J L b δ 0 0).2.2.2.1 _ (fun i t => g (ζ t) (ι i)) P.1 (fun i => w550517 (.inl (ι i)))
        ((w824431 P).totalDegree_le.trans (w303567 P)))).2.2.2.1)
    (fun t => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun t => by
      rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
      exact forall_congr' fun P => by simp)
    (fun l p => (w055909 J L b 2 0 0).2.2.2.1 _ (fun (r : Fin D.n × Fin q) t => G (ζ t) r.1 r.2) (k l p) (fun r => w550517 (.inr r)) (w456038 l p)) w862646
    (c2 _ .inr x (by omega) (by rw [Fintype.card_sum, cd]; omega)) hT (S.image tt) (fun t p => v (y (ζ t)) p.1 p.2)
    (Finset.forall_mem_image.2 fun p hp => by
      rw [w470490 _ (w279451 _), w374330 _ (w279451 _), ht p hp]
      exact ⟨(hS p hp).1.2, (hS p hp).2.2.1, fun _ => (hS p hp).2.2.2 _ _⟩) (by
      rw [Finset.card_image_of_injOn fun p hp p' hp' h => (ht p hp).symm.trans ((congrArg (fun t => y (ζ t)) h).trans (ht p' hp')), cd]
      exact (mul_le_mul (Nat.cast_le.2 w330657) (Real.rpow_le_rpow_of_exponent_le hT (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 w023185))) (Real.rpow_nonneg (zero_le_one.trans hT) _) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 a1) (Finset.mem_image.1 a2)
  choose H H0 hH using h7
  rw [← h3] at h5
  have w277002 : η 0 ∈ w720778 a := h3 ▸ w279451 _
  have w747348 : AnalyticAt ℂ (fun s => D.co D.y₀ (y (η s))) 0 :=
    AnalyticAt.comp (g := fun z => D.co D.y₀ (y z)) (f := η) (w443008.2.2.1 _ (w582664 w277002)) h2
  obtain ⟨ρ, r1, r2⟩ := w808087 (w747348.eventually_analyticAt.and (h1.eventually_analyticAt.and ((h2.continuousAt.eventually
    ((op.eventually_mem w277002).and (eventually_nhdsWithin_iff.1 (hz _ w277002).2.2))).and
      (w911673.and (eventually_all.2 fun e => eventually_all.2 (hH e))))))
  have w125775 := fun t ht => w443008.2.1 (w582664 (r1 t ht).2.2.1.1)
  refine ⟨p, hp, p', hp', fun t => y (η (ρ * t)), fun t => v152324 (d (ρ * t)), ⟨w499379 fun t ht => (r1 t ht).1, w125775,
    by_contra fun o => h5 (r2 (fun s => η s = η 0) fun t ht => by_contra fun w =>
      o ⟨t, ht, by simpa only [mul_zero] using (r1 t ht).2.2.1.2 w⟩)⟩, w499379 (f := d) fun t ht => (r1 t ht).2.1, ?_, ?_,
    fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht => ⟨⟨w125775 t ht, (w470490 _ (r1 t ht).2.2.1.1).1 (r1 t ht).2.2.2.1.1⟩,
      (w374330 _ (r1 t ht).2.2.1.1 _).1 (r1 t ht).2.2.2.1.2⟩⟩
  · change y (η (ρ * 0)) = p
    rw [mul_zero, h3, ht p hp]
  · change v152324 (d (ρ * 0)) = _
    rw [mul_zero, h4, ht p' hp']
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl
end w399838.v999912.w422978
