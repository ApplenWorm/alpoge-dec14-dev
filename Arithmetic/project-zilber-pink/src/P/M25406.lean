import P.M09945

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.K
open Matrix MvPolynomial W W.w438850 A Filter Topology

variable {D : w063846} {M w r Δ Y : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} {y : w295602 D.n ℝ} {β : Fin (v426578 D) → w295602 D.n ℂ}
  {cd : w295602 D.n ℝ → Fin (v426578 D) → ℂ} {σ : Type} {wt : σ → ℕ} {u : w295602 D.n ℝ → σ → ℂ} {ι : Fin r → σ}
theorem v072991 (E : v200799 D M w z Δ) (k : ℕ) : ∃ ρ ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ v426578 D, ∃ x : w295602 D.n ℝ → Fin ρ → ℂ,
    (∀ i, D.w387038 M k (x · i)) ∧ ∀ f, D.w387038 M k f → ∃ a : Fin ρ → ℂ, ∀ y ∈ D.X, f y = ∑ i, a i * x y i := by
  obtain ⟨ρ, h, I, ⟨J, w513829⟩, h1⟩ := w147694 (fun (y : D.X) (f : {f // D.w387038 M k f}) => f.1 y) _
    fun n J => E.dim M k n _ E.pos.2.1 fun i => (J i).2
  exact ⟨ρ, h, fun y i => (J i).1 y, fun i => (J i).2, fun f hf => (h1 J w513829 ⟨f, hf⟩).imp fun a ha y hy => ha ⟨y, hy⟩⟩
variable (c : w688233 D β cd) (E : v200799 D M w z Δ)
include c E
theorem w688233.v392561 [Fintype σ] (bs : w006228) (w807418 : w050716) (pr : w926680.w487890) (sd : w129353) (S : w886607 M w z wt u ι) (hd : w943908 D.X wt u (v426578 D) Y)
    (w579066 : ∀ o, 0 < wt o) {lam : ℂ} (w702372 : lam ≠ 0) (G : (Fin (v426578 D + 1) → Fin r → ℂ) → MvPolynomial σ ℂ)
    (hG : ∀ A, IsWeightedHomogeneous wt (G A) (w * (v426578 D + 1) + 1) ∧ ∀ y ∈ D.X, eval (u y) (G A) = lam * v778588 D β (w975141 z A) y ^ w)
    (N : ℕ) (hN : ∑ o, Y * (v426578 D + 1) ^ v426578 D * (Y * (v426578 D + 1) ^ v426578 D * (w * (v426578 D + 1) + 1)) * wt o < N)
    (hm : w * (v426578 D + 1) + 1 ≤ N) (hy : y ∈ D.X) : ∃ q : MvPolynomial (Fin (v426578 D + 1) × Fin r) ℂ, q ≠ 0 ∧
      q.totalDegree ≤ Y * (N + 1) ^ v426578 D * (w * (v426578 D + 1) + 2) ∧ ∀ A : Fin (v426578 D + 1) → Fin r → ℂ, eval A.uncurry q ≠ 0 →
        ∀ v ∈ w065886 D.X wt u, (∀ j, ∑ i, A j i * v (ι i) = w975141 z A y j) → eval v (G A) = 0 → ∀ i, v (ι i) = 0 := by
  obtain ⟨A, a1, a2, a3, w560602⟩ := c.w317323 E pr sd hy
  have h0 := w628545 E E.pos.2.1 S a1
  let g : (Fin (v426578 D + 1) × Fin r → ℂ) → Option (Fin (v426578 D + 1)) → MvPolynomial σ ℂ := fun a o => o.elim (G a.curry) fun j =>
    C (w975141 z a.curry y 0) * v642264 ι (a.curry j) - C (w975141 z a.curry y j) * v642264 ι (a.curry 0)
  have hg : ∀ a o, IsWeightedHomogeneous wt (g a o) (w788783 (w * (v426578 D + 1) + 1) o) := fun a o => by
    cases o
    exacts [(hG _).1, ((S.v642264 _).C_mul _).sub ((S.v642264 _).C_mul _)]
  have hk : ∀ o : Option (Fin (v426578 D + 1)), w788783 (w * (v426578 D + 1) + 1) o ≤ N := fun o => by
    cases o
    exacts [hm, le_trans (Nat.le_add_left _ _) hm]
  have w168457 := fun (j : Fin (v426578 D + 1)) (x : Fin r → ℂ) => w573793 (Prod.mk j) x
  obtain ⟨n, n1, H, h1, h2, -, h3⟩ := c.v182749 E S hd h0 (hG A).1
  have hp : eval (fun o : Option _ => o.elim 0 (Fin.cons 1 0 : Fin (v426578 D + 1) → ℂ)) H ≠ 0 := fun hp => by
    obtain ⟨v, v1, v2, v3⟩ := h3 _ hp
    obtain ⟨x, hx, l, rfl⟩ := c.w795022 bs w807418 E S (S.v642264 (A 0)) (by simpa only [w258334, S.eq] using a3) v1
      (by rw [w258334, v3]; exact one_ne_zero)
    have w490815 : ∀ j, l * w975141 z A x j = (Fin.cons 1 0 : Fin (v426578 D + 1) → ℂ) j := fun j => by
      simpa only [S.one, S.eq, pow_one, Finset.mul_sum, mul_left_comm l, Option.elim_some] using v3 j
    have w269817 := mul_ne_zero_iff.1 ((w490815 0).trans_ne one_ne_zero)
    refine mul_ne_zero (pow_ne_zero _ w269817.1) ?_ ((w941637.v563462 (RingHom.id ℂ) (hG A).1 l (u x)).symm.trans v2)
    exact ((hG A).2 x hx).trans_ne (mul_ne_zero w702372 (pow_ne_zero _ (w560602 x hx (fun j =>
      (mul_eq_zero.1 (w490815 j.succ)).resolve_left w269817.1) w269817.2)))
  obtain ⟨q, w087246, w105579, w358612⟩ := w955998 hd g _ hg (w * (v426578 D + 1) + 2) (fun x hx o => by
    cases o with
    | none =>
      refine ⟨C lam * (∑ J : Fin (v426578 D + 1) → Fin r, C (v778588 D β (fun x => z x ∘ J) x) * ∏ j, X (j, J j)) ^ w,
        (((IsHomogeneous.sum _ _ (∑ _j : Fin (v426578 D + 1), 1) fun J _ => (IsHomogeneous.prod _ _ _ fun j _ =>
          isHomogeneous_X ℂ _).C_mul _).pow w).C_mul _).totalDegree_le.trans (by simp [mul_comm]), fun a => ?_⟩
      rw [show eval (u x) (g a none) = _ from (hG _).2 x hx, c.w336737 (fun i => (E.w357546 i).1.1) _ hx]
      simp [mul_comm]
    | some j => exact ⟨_, (((w168457 0 (z y)).mul (w168457 j (z x))).sub ((w168457 j (z y)).mul (w168457 0 (z x)))).totalDegree_le.trans (by omega),
        fun a => by simp [g, w258334, S.eq, mul_comm]⟩) N hk A.uncurry (w546767 _ _ N (fun o => by
    obtain ⟨n', w570428, H', h4, h5, -⟩ := c.v182749 E S hd h0 (isWeightedHomogeneous_X ℂ wt o)
    have := v509967 (Ideal.span (Set.range fun p => w284578 D.X wt u (g A.uncurry p))) h1 (w353225 _ ((h2 H).2 dvd_rfl))
      (Ideal.subset_span ⟨none, rfl⟩) (fun j => Ideal.subset_span ⟨some j.succ, by
        show w284578 D.X wt u (C (w975141 z A y 0) * v642264 ι (A j.succ) - C (w975141 z A y j.succ) * v642264 ι (A 0)) = _
        rw [a2]; simp⟩) hp
      (h4.w857491 (w579066 o) _ _ (w353225 _ ((h5 H').2 dvd_rfl)))
    rw [← pow_mul] at this
    exact Ideal.pow_mem_of_pow_mem _ this (Nat.mul_le_mul w570428 (Nat.mul_le_mul_right _ n1))) hN)
  refine ⟨q, fun e => w087246 (by rw [e, map_zero]), w105579, fun B hB v v1 v2 v3 i => ?_⟩
  have h4 : IsWeightedHomogeneous wt (X (ι i) ^ N : MvPolynomial σ ℂ) N := by simpa using (S.x i).pow N
  obtain ⟨a, w747348, w583709⟩ := comp (hg _) h4 hk (w358612 _ hB _ h4)
  have h5 := w553927 (h4.sub (IsWeightedHomogeneous.sum Finset.univ _ _ fun p _ => Nat.sub_add_cancel (hk p) ▸
    (w747348 p).mul (hg B.uncurry p))) (fun x hx => by rw [map_sub, w583709 x hx]; simp) v1
  rw [map_sub, map_sum, Finset.sum_eq_zero fun p _ => ?_, sub_zero, map_pow, eval_X] at h5
  · exact eq_zero_of_pow_eq_zero h5
  · rw [map_mul]
    refine mul_eq_zero_of_right _ ?_
    cases p
    · exact v3
    · show eval v (C _ * v642264 ι (B _) - C _ * v642264 ι (B 0)) = 0
      rw [map_sub, map_mul, map_mul, eval_C, eval_C, w258334, w258334, v2, v2]
      exact sub_eq_zero.2 (mul_comm _ _)
theorem w688233.w246104 {A : Fin (v426578 D + 1) → Fin r → ℂ} (h : w049370 z A) (hy : y ∈ D.X) : w975141 z A y ≠ 0 := by
  refine fun e => w096560 E hy (funext fun i => ?_)
  obtain ⟨n, -, H, h1, -, h2, -⟩ := c.v182749 E (w796195 E) (v957260 E E.pos.2.1 E.pos.2.2.2.1 (w796195 E).w357546 le_rfl)
    (w628545 E E.pos.2.1 (w796195 E) h) ((w796195 E).x i)
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 (h1.w857491 one_pos _ _ ((h2 _ H h1.hom).2 dvd_rfl y hy))
  rw [e, eval_X] at ha
  exact eq_zero_of_pow_eq_zero (ha.symm.trans (by simp))
def v974390 {R : Type} [Semiring R] (e : ℕ) (Y : R) : R :=
  Y * ((Y + Y * Y) * (Y * (e + 1) ^ e * (Y * (e + 1) ^ e * Y)) + Y + 1) ^ e * (Y + 1)
set_option maxHeartbeats 800000 in
theorem w688233.v152324 (bs : w006228) (w807418 : w050716) (pr : w926680.w487890) (sd : w129353) {lam : ℂ} (w702372 : lam ≠ 0) (w223984 : Δ * M ^ D.n ^ 2 * w ^ v426578 D ≤ Y)
    (y2 : w * (v426578 D + 1) + 1 ≤ Y) (w501625 : r ≤ Y) (w822701 : Δ * M ^ D.n ^ 2 * (w * (w * (v426578 D + 1) + 1) + 1) ^ v426578 D ≤ Y)
    (Ξ : Finset (w295602 D.n ℝ)) (w943557 : ↑Ξ ⊆ D.X) : ∃ A : Fin (v426578 D + 1) → Fin r → ℕ, (∀ j i, A j i ≤ (Ξ.card + 1) * v974390 (v426578 D) Y) ∧
      w049370 z (fun j i => A j i) ∧ ∃ n ≤ Y * (v426578 D + 1) ^ v426578 D, ∃ H, w463224 (w * (v426578 D + 1) + 1) n H ∧
      (∀ j F, IsWeightedHomogeneous (w788783 (w * (v426578 D + 1) + 1)) F j → ((∀ y ∈ D.X, eval (fun o : Option _ =>
        o.elim (lam * v778588 D β (w975141 z fun j i => A j i) y ^ w) (w975141 z (fun j i => A j i) y)) F = 0) ↔ H ∣ F)) ∧
      ∀ y ∈ Ξ, eval (fun o : Option _ => o.elim 0 (w975141 z (fun j i => A j i) y)) H ≠ 0 := by
  obtain ⟨ρ, r1, x, x1, w838305⟩ := v072991 E (w * (w * (v426578 D + 1) + 1))
  have S : w886607 M w z (Sum.elim 1 fun _ => w * (v426578 D + 1) + 1) (fun y => Sum.elim (z y) (x y)) .inl :=
    ⟨fun o => by cases o; exacts [(w796195 E).w357546 _, x1 _], fun _ => rfl, fun _ _ => rfl⟩
  have hd := v957260 E E.pos.2.1 E.pos.2.2.2.1 S.w357546 w223984
  choose a ha using fun A => w838305 _ (w793679 lam (w638585 (w514545 pr E c.bs A) w))
  have hG : ∀ A, IsWeightedHomogeneous (Sum.elim 1 fun _ => w * (v426578 D + 1) + 1) (v642264 (Sum.inr : _ → Fin r ⊕ _) (a A))
      (w * (v426578 D + 1) + 1) ∧ ∀ y ∈ D.X, eval (Sum.elim (z y) (x y)) (v642264 .inr (a A)) = lam * v778588 D β (w975141 z A) y ^ w := fun A =>
    ⟨IsWeightedHomogeneous.sum _ _ _ fun i _ => (isWeightedHomogeneous_X ℂ _ (Sum.inr i)).C_mul _,
      fun y hy => (w258334 _ _).trans (ha A y hy).symm⟩
  generalize hn : Y * (v426578 D + 1) ^ v426578 D = n₀
  have e1 : v974390 (v426578 D) Y = Y * ((Y + Y * Y) * (n₀ * (n₀ * Y)) + Y + 1) ^ v426578 D * (Y + 1) := by rw [← hn]; rfl
  have w279962 : 0 < Y := by omega
  choose! q q0 w087246 w105579 using fun y hy => c.v392561 E bs w807418 pr sd S hd (fun o => by cases o <;> simp) w702372 _ hG
    ((Y + Y * Y) * (n₀ * (n₀ * Y)) + Y) (by
      rw [← Finset.mul_sum, hn, mul_comm]
      refine lt_add_of_le_of_pos (Nat.mul_le_mul ?_ (by gcongr)) w279962
      simpa using add_le_add w501625 (Nat.mul_le_mul (r1.trans w822701) y2)) (by omega) (y := y) hy
  obtain ⟨A₀, h0⟩ := c.w857505 E
  obtain ⟨p, p0, p1, p2⟩ := c.w423843 E w223984 h0
  obtain ⟨A, a1, a2⟩ := w623496 _ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun y hy => q0 y (w943557 hy))
    fun e : p = 0 => p0 (by rw [e, map_zero]))
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at a2
  have w379032 := p2 (fun j i => A (j, i)) a2.2
  obtain ⟨n, n1, H, h1, -, h2, h3⟩ := c.v182749 E S hd (w628545 E E.pos.2.1 S w379032) (hG fun j i => A (j, i)).1
  refine ⟨A.curry, fun j i => (a1 _).trans ((totalDegree_mul _ _).trans ?_), w379032, n, hn ▸ n1, H, h1, fun j F hF =>
    Iff.trans (forall₂_congr fun y hy => by rw [(hG _).2 y hy]; rfl) (h2 j F hF), fun y hy h => ?_⟩
  · rw [add_mul, one_mul, e1]
    refine add_le_add ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun y hy => (w087246 y (w943557 hy)).trans
      (Nat.mul_le_mul_left _ (by omega)))) (p1.trans ?_)
    rw [hn]
    have := Nat.mul_le_mul (w501625.trans (Nat.le_add_right Y (Y * Y)))
      ((Nat.le_mul_self n₀).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ w279962)))
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by omega)
  · obtain ⟨v, v1, v2, v3⟩ := h3 _ h
    have hy' : y ∈ D.X := w943557 (Finset.mem_coe.2 hy)
    have w490815 : ∀ j, ∑ i, (A (j, i) : ℂ) * v (Sum.inl i) = w975141 z (fun j i => (A (j, i) : ℂ)) y j := v3
    have h4 := w105579 y hy' (fun j i => (A (j, i) : ℂ)) (a2.1 y hy) v v1 w490815 v2
    have h5 := c.w246104 E w379032 hy'
    exact h5 (funext fun j => (w490815 j).symm.trans (Finset.sum_eq_zero fun i _ => by rw [h4 i, mul_zero]))
def w623347 (e : ℕ) (Y L B : ℝ) : ℝ := (Y + 1) * w810668 e (Y * (e + 1) ^ e) Y (Y * ((e + 1) * (L + 2 * v974390 e Y * Y) + B)) +
  (L + 2 * v974390 e Y * Y) + Y * (e + 1) ^ e * Y
theorem w688233.w667821 (bs : w006228) (w807418 : w050716) (pr : w926680.w487890) (sd : w129353) (w511153 : w696546) {lam : ℂ} {Q : ℕ} {B : ℝ} (w858269 : 0 ≤ B)
    (hL : w156585 D M w z β lam Q B) (w223984 : Δ * M ^ D.n ^ 2 * w ^ v426578 D ≤ Y) (y2 : w * (v426578 D + 1) + 1 ≤ Y) (w501625 : r ≤ Y)
    (w822701 : Δ * M ^ D.n ^ 2 * (w * (w * (v426578 D + 1) + 1) + 1) ^ v426578 D ≤ Y) (hQ : Y * (Y * (v426578 D + 1) ^ v426578 D * Y) ≤ Q)
    (Ξ : Finset (w295602 D.n ℝ)) (w943557 : ↑Ξ ⊆ D.X) {B' : ℝ} (hB : w623347 (v426578 D) Y (Real.log (1 + Ξ.card)) B ≤ B') :
    ∃ s 𝔇, w289150 D z Ξ B' s 𝔇 ∧ (∃ h, w850611 D β M w s 𝔇 h) ∧ ∃ d, d ≠ 0 ∧ w134706 B' d ∧
      v441415 D.X B' (w * (v426578 D + 1) + 1) (fun y => d * (lam * v778588 D β s y ^ w)) s := by
  classical
  obtain ⟨-, w702372, S, s1, s2⟩ := hL
  obtain ⟨A, a1, w379032, n, n1, H, h1, h2, h3⟩ := c.v152324 E bs w807418 pr sd w702372 w223984 y2 w501625 w822701 (insert D.y₀ Ξ)
    (by rw [Finset.coe_insert]; exact Set.insert_subset w964983.P.w350410 w943557)
  have w579066 := E.pos.2.2.2.1
  have w448475 : w ≤ Y := (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_of_succ_le y2)
  have w590009 : (1 : ℝ) ≤ Y := by exact_mod_cast w579066.trans_le w448475
  have w763331 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (by simp)
  rw [w623347, show v974390 (v426578 D) (Y : ℝ) = (v974390 (v426578 D) Y : ℕ) by simp [v974390], show (Y : ℝ) * (v426578 D + 1) ^ v426578 D =
    (Y * (v426578 D + 1) ^ v426578 D : ℕ) by simp] at hB
  generalize v974390 (v426578 D) Y = δ at a1 hB
  generalize hB1 : Real.log (1 + Ξ.card) + 2 * δ * Y = B₁ at hB
  have w747348 : 0 ≤ B₁ := by rw [← hB1]; positivity
  have a2 : ∀ j, ∑ i, |((A j i : ℤ) : ℝ)| ≤ Real.exp B₁ := fun j => by
    have : ∑ i, A j i ≤ (1 + Ξ.card) * (2 * δ * Y) :=
      calc _ ≤ r * (2 * (1 + Ξ.card) * δ) := (Finset.sum_le_card_nsmul _ _ (2 * (1 + Ξ.card) * δ) fun i _ => (a1 j i).trans
            (Nat.mul_le_mul_right _             (by have := Finset.card_insert_le D.y₀ Ξ; omega))).trans (by simp)
        _ ≤ Y * (2 * (1 + Ξ.card) * δ) := Nat.mul_le_mul_right _ w501625
        _ = _ := by ring
    rw [← hB1, Real.exp_add, Real.exp_log (by positivity)]
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact le_trans (by exact_mod_cast this) (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp (2 * δ * Y))) (by positivity))
  generalize w347809 : (Y : ℝ) * ((v426578 D + 1) * B₁ + B) = B₂ at hB
  have w583709 : B₁ + B ≤ B₂ := by
    have : 0 ≤ v426578 D * B₁ := by positivity
    rw [← w347809]
    exact le_trans (by linarith) (le_mul_of_one_le_left (by positivity) w590009)
  set s := w975141 z fun j i => (A j i : ℂ) with hs
  have fs : ∀ j, D.w387038 M w (s · j) := w549861 E _
  have w665339 : D.w387038 M (w * (v426578 D + 1) + 1) (v778588 D β s) := w514545 pr E c.bs _
  have w605166 := w793679 lam (w638585 w665339 w)
  have w942729 : ∀ k a, D.w387038 M (w * k) a → (∀ y ∈ S, ∀ l, (∀ i, w134706 B (l * z y i)) → (∀ J, w134706 B (l ^ (w * (v426578 D + 1) + 1) *
      (lam * v778588 D β (fun x => z x ∘ J) y ^ w))) → w134706 B₂ (l ^ k * a y)) → w943200 D.X (w788783 k) (fun y o => o.elim (a y) (s y)) (v426578 D) Y
        (Y * (v426578 D + 1) ^ v426578 D * Y) B₂ := fun k a ha h => by
    refine c.w942729 E E.pos.2.1 w579066 (fun o => ?_) s1 ((Nat.mul_le_mul_right _ w448475).trans hQ) (fun y hy => ?_) w223984
    · cases o
      exacts [ha, (mul_one w).symm ▸ fs _]
    · obtain ⟨l, l1, w079641, w166225⟩ := s2 y hy
      refine ⟨l, l1, fun o => ?_⟩
      cases o with
      | none => exact h y hy l w079641 w166225
      | some j =>
        have := w249835.mono (w249835.v957874 Finset.univ (fun i => (A j i : ℤ)) _ (fun i _ => w079641 i) (a2 j)) w583709
        simpa [hs, Finset.mul_sum, mul_left_comm] using this
  obtain ⟨d, d0, d1, d2, d3⟩ := w212632 (w942729 _ _ w605166 fun y hy l _ w166225 => by
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (l ^ (w * (v426578 D + 1) + 1) * lam) w579066
    have := w249835.pow (w249835.v957874 (B' := (v426578 D + 1 : ℕ) * B₁) Finset.univ (fun J : Fin (v426578 D + 1) → Fin r => ∏ j, (A j (J j) : ℤ))
      (fun J => ζ * v778588 D β (fun x => z x ∘ J) y) (fun J _ => w938261 w579066 w858269 (by rw [mul_pow, hζ, mul_assoc]; exact w166225 J)) (by
        simp only [Int.cast_prod, Finset.abs_prod]
        rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun j i => |((A j i : ℤ) : ℝ)|, Real.exp_nat_mul]
        exact (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => a2 j).trans (by simp))) w
    rw [← mul_assoc, ← hζ, ← mul_pow, hs, c.w336737 (fun i => (E.w357546 i).1.1) _ (s1.1 hy), Finset.mul_sum]
    refine w249835.mono (by simpa [mul_left_comm] using this) ?_
    rw [← w347809]
    gcongr) (by linarith) h1 n1 y2 le_rfl h2
  have hz : ∀ i, ∃ d, d ≠ 0 ∧ w134706 (w810668 (v426578 D) (Y * (v426578 D + 1) ^ v426578 D : ℕ) Y B₂) d ∧
      v441415 D.X (w810668 (v426578 D) (Y * (v426578 D + 1) ^ v426578 D : ℕ) Y B₂) 1 (fun y => d * z y i) s := fun i => by
    obtain ⟨n', w570428, H', h4, -, h5, -⟩ := c.v182749 E (w796195 E) (v957260 E E.pos.2.1 w579066 (w796195 E).w357546 w223984) (w628545 E E.pos.2.1 (w796195 E) w379032)
      ((w796195 E).x i)
    simp only [eval_X] at h5
    obtain ⟨d, a, b, e, -⟩ := w212632 (w942729 1 _ ((w796195 E).w357546 i) fun y _ l w079641 _ => w249835.mono (by simpa using w079641 i) (by linarith))
      (by linarith) h4 w570428 (w579066.trans_le w448475) le_rfl h5
    exact ⟨d, a, b, e⟩
  choose t t0 t1 t2 using hz
  have w570428 : ((n * (w * (v426578 D + 1) + 1) : ℕ) : ℝ) ≤ (Y * (v426578 D + 1) ^ v426578 D : ℕ) * Y := by exact_mod_cast Nat.mul_le_mul n1 y2
  have w462446 : 0 ≤ w810668 (v426578 D) (Y * (v426578 D + 1) ^ v426578 D : ℕ) Y B₂ := by
    have : 0 ≤ B₂ := by linarith
    rw [w810668]; positivity
  generalize w810668 (v426578 D) (Y * (v426578 D + 1) ^ v426578 D : ℕ) Y B₂ = B₄ at hB d1 d2 d3 t1 t2 w462446
  have w074350 := (Nat.cast_nonneg _).trans w570428
  have w623347 : 0 ≤ Y * B₄ := by positivity
  have w823203 : ∀ U : Finset (Fin r), w134706 (Y * B₄) (∏ i ∈ U, t i) := fun U => w249835.mono (w249835.v227210 U t _ fun i _ => t1 i) (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (U.card_le_univ.trans (by simpa using w501625))) w462446)
  have w748634 : ∀ i, v441415 D.X B' 1 (fun y => (∏ i, t i) * z y i) s := fun i => by
    simp only [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact w986837 (w306053 (t2 i) (w823203 _)) (by linarith)
  have w874698 := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => t0 i
  have ev : ∀ x, eval x (C d * (optionEquivLeft ℂ _ H).coeff 0) ≠ 0 ↔ eval (fun o : Option _ => o.elim 0 x) H ≠ 0 := fun x => by
    rw [map_mul, eval_C, w651308, mul_ne_zero_iff_left d0]
  have hh := (h1.co 0).C_mul d
  have w627172 := hh.totalDegree fun e => (ev _).2 (h3 _ (Finset.mem_insert_self _ _)) (by rw [e, map_zero])
  have h4 := (h2 _ H h1.hom).2 dvd_rfl
  refine ⟨s, C d * (optionEquivLeft ℂ _ H).coeff 0, ⟨⟨fun j i => A j i, fun j i => (Finset.single_le_sum (f := fun i =>
    |((A j i : ℤ) : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans ((a2 j).trans (Real.exp_le_exp.2 (by linarith))),
    fun y => funext fun j => Finset.sum_congr rfl fun i _ => congrArg (· * _) (Int.cast_natCast _).symm⟩, ⟨_, w874698, w249835.mono (w823203 _) (by linarith), w748634⟩,
    by rw [w627172]; exact w570428.trans (by linarith), w627172.symm ▸ hh, fun μ => ?_, fun y hy => (ev _).2 (h3 y (Finset.mem_insert_of_mem hy)),
    ?_⟩, ?_, d, d0, w249835.mono d1 (by linarith), w986837 d2 (by linarith)⟩
  · rw [coeff_C_mul, optionEquivLeft_coeff_coeff]
    exact w249835.mono (d3 _) (by linarith)
  · simp only [ev]
    refine c.v738330 w511153 E fs (by omega) w605166 (c.w370474 E _ lam) (fun y _ h => by simp [h, w579066.ne']) H (fun y hy l => ?_)
      (C := Real.exp B' / ‖∏ i, t i‖) (by positivity) fun y hy => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    · refine Eq.trans (congrArg (fun x => eval x H) (funext fun o => ?_))
        ((w941637.v563462 (RingHom.id ℂ) h1.hom l _).trans (mul_eq_zero_of_right _ (h4 y hy)))
      cases o <;> simp
    · obtain ⟨P, -, -, p1, p2⟩ := w748634 i
      rw [div_mul_eq_mul_div, le_div_iff₀' (norm_pos_iff.2 w874698), ← norm_mul, ← pow_one ‖s y‖]
      exact p2 (RingEquiv.refl ℂ) _ _ (p1 y hy)
  · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w579066.ne'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h1.pos.ne'
    refine ⟨_, c.bs, ⟨_, w186267 (w793679 (-d * lam) (w638585 w665339 w)) (w249380 (k := (w + 1) * (n * ((w + 1) * (v426578 D + 1) + 1)))
      (Finset.range (n + 1))
      (F := fun i y => eval (s y) ((optionEquivLeft ℂ _ H).coeff (i + 1)) * (lam * v778588 D β s y ^ (w + 1)) ^ i) fun i hi => ?_),
      ?_⟩, fun y hy => ?_⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      convert w186267 (w001615 (wt := 1) (fun j => (mul_one (w + 1)).symm ▸ fs j) (h1.co (i + 1))) (w638585 w605166 i) using 1
      rw [show i + j + 1 - (i + 1) = j by omega]
      ring
    · rw [w627172, Nat.sub_zero]
      ring
    · have h5 := (opt (s y) _ H).trans (h4 y hy)
      rw [Polynomial.eval₂_eq_sum_range, h1.deg, Finset.sum_range_succ', pow_zero, mul_one] at h5
      rw [map_mul, eval_C, show eval (s y) _ = _ from eq_neg_of_add_eq_zero_right h5]
      simp only [pow_succ (lam * _), ← mul_assoc, ← Finset.sum_mul]
      show _ * -((∑ i ∈ _, eval (s y) _ * _) * _ * _) = _
      ring

def w580876 {R : Type} [Semiring R] (n : ℕ) (x : R) : R := x * x ^ n ^ 2 * (x * (x * (n + 1) + 1) + 1) ^ n + (x * (n + 1) + 1)
omit c in
theorem w147837 {n : ℕ} (hn : D.n ≤ n) (hM : M ≤ Δ) : v426578 D ≤ n ∧ Δ * M ^ D.n ^ 2 * w ^ v426578 D ≤ w580876 n Δ ∧ w * (v426578 D + 1) + 1 ≤ w580876 n Δ ∧
    r ≤ w580876 n Δ ∧ Δ * M ^ D.n ^ 2 * (w * (w * (v426578 D + 1) + 1) + 1) ^ v426578 D ≤ w580876 n Δ := by
  have h1 : v426578 D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_width _).trans hn)
  obtain ⟨-, M0, -, w579066, h2⟩ := E.pos
  have h3 : w ≤ Δ := by omega
  have h4 : Δ * M ^ D.n ^ 2 * (w * (w * (v426578 D + 1) + 1) + 1) ^ v426578 D ≤ w580876 n Δ := le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left hM _).trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left hn _))))
    ((Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_le_pow_left (by simp only [Nat.cast_id]; gcongr) _))) (Nat.le_add_right _ _)
  have h5 : Δ * (n + 1) + 1 ≤ w580876 n Δ := Nat.le_add_left _ _
  have w911673 : Δ ≤ Δ * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨h1, le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_succ _)) _)) h4,
    le_trans (by gcongr) h5, by omega, h4⟩
omit c E in
theorem w667821 : w240612 := by
  intro bs w159904 pr w807418 w511153 sd n
  obtain ⟨k, hk⟩ := w405995 (P := fun e c => (∀ x : ℝ, x ≥ 0 → |w580876 n x * (w580876 n x * (e + 1) ^ e * w580876 n x)| ≤ (x + 2) ^ c) ∧
      ∀ x : ℝ, x ≥ 0 → |w623347 e (w580876 n x) x x| ≤ (x + 2) ^ c) (fun e => by
    refine Eventually.and (show v921748 _ from ?_) (show v921748 _ from ?_) <;> simp only [w623347, w810668, v974390, w580876] <;>
      with_reducible_and_instances repeat' first | exact v921748.v011996 | exact v921748.const _ | apply v921748.add | apply v921748.mul | apply v921748.pow) n
  refine ⟨k, fun D r M w z Δ hn hM E β lam B w858269 hL Ξ w943557 => ?_⟩
  obtain ⟨cd, c⟩ := ex w159904 hL.1
  obtain ⟨w253539, w223984, y2, w501625, w822701⟩ := w147837 E hn hM
  have e1 : ((w580876 n Δ : ℕ) : ℝ) = w580876 n (Δ : ℝ) := by simp [w580876]
  have w763331 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (by simp)
  have w109557 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  refine c.w667821 E bs w807418 pr sd w511153 w858269 hL w223984 y2 w501625 w822701 ?_ Ξ w943557 (le_trans ?_ ((le_abs_self _).trans ((hk _ w253539).2 _ (by positivity))))
  · have := (le_abs_self _).trans ((hk _ w253539).1 _ w109557)
    rw [← e1] at this
    exact_mod_cast this
  · have h1 : w580876 n (Δ : ℝ) ≤ w580876 n (Δ + B + Real.log (1 + Ξ.card)) := by
      simp only [w580876]
      gcongr <;> linarith
    have h2 : 0 ≤ w580876 n (Δ : ℝ) := e1 ▸ Nat.cast_nonneg _
    rw [e1]
    generalize w580876 n (Δ : ℝ) = a, w580876 n (Δ + B + Real.log (1 + Ξ.card)) = b at h1 h2
    have h3 := h2.trans h1
    simp only [w623347, w810668, v974390]
    gcongr <;> linarith

end w581521.w632733.K
