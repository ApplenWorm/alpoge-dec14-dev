module

public import P.M20143
public import P.M08206
public import P.M23710
public import P.M43273
public import P.M07785
public import P.M54562
public import P.M01150

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w831772

variable {A : v746865} {k : ℕ} (F : w831772 A k)

def w937871 (a : ℕ) (c : Fin k) (n : ℕ) : ℝ :=
  (a : ℝ) ^ (2 * n + 1 - n / k) *
    (∏ m ∈ (Finset.range n).filter (fun m => F.v111767 c m ≠ F.v111767 c n),
      |((F.node (F.v111767 c n) - F.node (F.v111767 c m) : ℤ) : ℝ)|) *
    ∏ v, |((F.u a (F.v111767 c n) v : ℤ) : ℝ)| ^ (-((2 * F.w669257 : ℕ) : ℤ))

theorem w056470 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.w669257))) {w786328 : Matrix (Fin (2 * F.w669257) × Fin k) (Fin (k * (2 * F.w669257))) ℚ}
    (hPQ : (w837720 ℚ F.v139598 * F.v593690 a) * w786328 = 1) : ∃ lam : ℚ,
      |lam| = (a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
          (∏ m ∈ (Finset.range n).filter (fun m => F.v111767 c m ≠ F.v111767 c n),
            |((F.node (F.v111767 c n) - F.node (F.v111767 c m) : ℤ) : ℚ)|) *
          ∏ v, |((F.u a (F.v111767 c n) v : ℤ) : ℚ)| ^ (-((2 * F.w669257 : ℕ) : ℤ)) ∧ lam ≠ 0 ∧
      F.w320826 a c n * w786328 *
          w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) (k * (2 * F.w669257) - n) (k * (2 * F.w669257)) =
        lam • w781849 (F.w982502 a (F.v111767 c n)) (k * (2 * F.w669257) - n) ∧
      F.w338451 a c n * w786328 *
          w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) (k * (2 * F.w669257) - n) (k * (2 * F.w669257)) = 0 := by
  obtain ⟨lam, w605702, w908846⟩ := F.w985611 ha hu c n
  have w740422 : lam ≠ 0 := by
    rw [← abs_pos, w605702]
    refine mul_pos (mul_pos (pow_pos (by exact_mod_cast (show 0 < a by omega)) _)
      (Finset.prod_pos fun m hm => ?_))
      (Finset.prod_pos fun v _ => zpow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (hu _ v))) _)
    rw [abs_pos, Int.cast_ne_zero, sub_ne_zero]
    exact fun h => (Finset.mem_filter.mp hm).2 (F.inj h).symm
  refine ⟨lam, w605702, w740422, Matrix.ext_iff_mulVec.mpr fun f => ?_, Matrix.ext_iff_mulVec.mpr fun f => ?_⟩
  · have key := w908846 f (w786328 *ᵥ (w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) (k * (2 * F.w669257) - n)
      (k * (2 * F.w669257)) *ᵥ f)) (by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec])
    funext u
    cases u
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, ← key.2]
    rfl
  · have key := w908846 f (w786328 *ᵥ (w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) (k * (2 * F.w669257) - n)
      (k * (2 * F.w669257)) *ᵥ f)) (by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec])
    funext m
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec, Pi.zero_apply]
    by_cases hm : (m : ℕ) < n
    · rw [← key.1 m hm]
      simp only [Matrix.mulVec, dotProduct, w831772.w338451, Matrix.of_apply, if_pos hm]
    · simp only [Matrix.mulVec, dotProduct, w831772.w338451, Matrix.of_apply, if_neg hm, zero_mul,
        Finset.sum_const_zero]

theorem w035674 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.w669257)) :
    ∃ (G : Matrix (Fin (k * (2 * F.w669257) - n)) (Fin (k * (2 * F.w669257))) ℚ)
      (H : Matrix (Fin (k * (2 * F.w669257))) (Fin (k * (2 * F.w669257))) ℚ),
      G * w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) (k * (2 * F.w669257) - n) (k * (2 * F.w669257)) = 1 ∧
      (1 - w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) (k * (2 * F.w669257) - n) (k * (2 * F.w669257)) * G) *
        (w837720 ℚ F.v139598 * F.v593690 a) = H * F.w338451 a c n := by
  obtain ⟨s, hs⟩ := w186672.w407058 F (a := a) c n (k * (2 * F.w669257) - n)
    (k * (2 * F.w669257)) (by omega)
  have hG : w837720 ℚ s *
      w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) (k * (2 * F.w669257) - n) (k * (2 * F.w669257)) = 1 := by
    rw [← w186672.w666858, ← w748890.v146168, hs, w748890.v719688]
  obtain ⟨H, hH⟩ := w186672.w303044 (F.w338451 a c n)
    ((1 - w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) (k * (2 * F.w669257) - n) (k * (2 * F.w669257)) *
      w837720 ℚ s) * (w837720 ℚ F.v139598 * F.v593690 a)) fun x hx => by
    obtain ⟨f, hf⟩ := F.w965160 ha hu c hn x fun m hm => by
      have := congrFun hx m
      simpa [w831772.w338451, Matrix.mulVec, dotProduct, hm] using this
    rw [← Matrix.mulVec_mulVec, hf, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, hG, Matrix.mul_one, sub_self, Matrix.zero_mulVec]
  exact ⟨w837720 ℚ s, H, hG, hH⟩

theorem w864603 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.w669257)) {w786328 : Matrix (Fin (2 * F.w669257) × Fin k) (Fin (k * (2 * F.w669257))) ℚ}
    (hQP : w786328 * (w837720 ℚ F.v139598 * F.v593690 a) = 1) :
    (v747052.Sub.v663963 (F.w338451 a c n) ⊥ : A.M.Sub (Fin (2 * F.w669257) × Fin k)) ≤
      v747052.Sub.map (w786328 * w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) (k * (2 * F.w669257) - n)
        (k * (2 * F.w669257))) ⊤ := by
  obtain ⟨G, H, -, hH⟩ := w035674 F ha hu c hn
  rw [v747052.Sub.w432579]
  intro x hx
  rw [v747052.Sub.v205885, v747052.Sub.v860310] at hx
  have h1 : v089970 A.M.W (w837720 ℚ F.v139598 * F.v593690 a) x =
      v089970 A.M.W (w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) (k * (2 * F.w669257) - n) (k * (2 * F.w669257)) * G)
        (v089970 A.M.W (w837720 ℚ F.v139598 * F.v593690 a) x) := by
    have h2 := congrArg (v089970 A.M.W H) hx
    rw [map_zero, ← w963817, ← hH, w963817, w234840, v834731] at h2
    exact sub_eq_zero.mp h2
  refine v747052.Sub.v501117.mpr ⟨v089970 A.M.W (G * (w837720 ℚ F.v139598 * F.v593690 a)) x, v747052.Sub.v900321 _, ?_⟩
  rw [w963817 w786328, w963817 G, ← w963817 _ G, ← h1, ← w963817 w786328, hQP, v834731]

theorem w228507 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.w669257)))
    {w786328 : Matrix (Fin (2 * F.w669257) × Fin k) (Fin (k * (2 * F.w669257))) ℚ}
    (hQP : w786328 * (w837720 ℚ F.v139598 * F.v593690 a) = 1) (hPQ : (w837720 ℚ F.v139598 * F.v593690 a) * w786328 = 1) :
    F.w116281 a c n = F.S ⊓ v747052.Sub.map (w786328 * w165934 (∏ m ∈ Finset.range n, F.w900565 a c m)
      (k * (2 * F.w669257) - n) (k * (2 * F.w669257))) ⊤ := by
  obtain ⟨lam, -, -, -, hb⟩ := w056470 F ha hu c n hPQ
  unfold w831772.w116281
  congr 1
  refine le_antisymm (w864603 F ha hu c n.2.le hQP) ?_
  rw [v747052.Sub.w122697, v747052.Sub.v915491, ← Matrix.mul_assoc, hb, v747052.Sub.v306500]

theorem w410013 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.w669257)))
    {w786328 : Matrix (Fin (2 * F.w669257) × Fin k) (Fin (k * (2 * F.w669257))) ℚ}
    (hQP : w786328 * (w837720 ℚ F.v139598 * F.v593690 a) = 1) (hPQ : (w837720 ℚ F.v139598 * F.v593690 a) * w786328 = 1) :
    (F.w116281 a c n).map (w837720 ℚ F.v139598 * F.v593690 a) = (F.E.w915440 (k * (2 * F.w669257) - n)).map
      (w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) (k * (2 * F.w669257) - n) (k * (2 * F.w669257))) := by
  have hn := n.2
  have e1 : (F.S.map (w837720 ℚ F.v139598 * F.v593690 a) : A.M.Sub (Fin (k * (2 * F.w669257)))) =
      F.E.w915440 (k * (2 * F.w669257)) := by
    rw [← v747052.Sub.v708928, w186672.w825796 F ha, w650365.w044780]
  have e2 : (v747052.Sub.map (w786328 * w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) (k * (2 * F.w669257) - n)
      (k * (2 * F.w669257))) ⊤).map (w837720 ℚ F.v139598 * F.v593690 a) = v747052.Sub.map (w165934 (∏ m ∈ Finset.range n,
        F.w900565 a c m) (k * (2 * F.w669257) - n) (k * (2 * F.w669257))) (⊤ : A.M.Sub (Fin (k * (2 * F.w669257) - n))) := by
    rw [v747052.Sub.v708928, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have w694113 := w186672.w884041 F ha hu c n (k * (2 * F.w669257) - n) (k * (2 * F.w669257)) (by omega)
  rw [w228507 F ha hu c n hQP hPQ, v747052.Sub.w922803 hPQ hQP, v747052.Sub.v584414,
    ← v747052.Sub.w922803 hPQ hQP, ← v747052.Sub.w922803 hPQ hQP, e1, e2, ← w694113, v747052.Sub.v116500,
    inf_comm]

theorem w106099 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.w669257))) :
    F.w116281 a c ((n : ℕ) + 1) = F.w116281 a c n ⊓ v747052.Sub.v663963 (F.w320826 a c n) ⊥ := by
  have key : ∀ (j : ℕ) (x : Fin (2 * F.w669257) × Fin k → A.M.W), v089970 A.M.W (F.w338451 a c j) x = 0 ↔
      ∀ m : Fin (k * (2 * F.w669257)), (m : ℕ) < j → v089970 A.M.W (F.v388986 a c) x m = 0 := by
    intro j x
    rw [funext_iff]
    refine forall_congr' fun m => ?_
    by_cases hm : (m : ℕ) < j
    · simp only [w830422, w831772.w338451, Matrix.of_apply, if_pos hm, Pi.zero_apply]
      exact ⟨fun h _ => h, fun h => h hm⟩
    · simp only [w830422, w831772.w338451, Matrix.of_apply, if_neg hm, zero_smul,
        Finset.sum_const_zero, Pi.zero_apply]
      exact ⟨fun _ h => absurd h hm, fun _ => trivial⟩
  have w196819 : ∀ x : Fin (2 * F.w669257) × Fin k → A.M.W,
      v089970 A.M.W (F.w320826 a c n) x = 0 ↔ v089970 A.M.W (F.v388986 a c) x n = 0 := by
    intro x
    simp only [funext_iff, Unique.forall_iff, Pi.zero_apply, w830422, w831772.w320826, Matrix.of_apply]
  unfold w831772.w116281
  rw [inf_assoc]
  congr 1
  ext x
  simp only [v747052.Sub.v695908, v747052.Sub.v205885, v747052.Sub.v860310, key, w196819]
  constructor
  · intro h
    exact ⟨fun m hm => h m (by omega), h n (by omega)⟩
  · rintro ⟨h1, h2⟩ m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
    · exact h1 m hm
    · rw [show m = n from Fin.ext hm]
      exact h2

theorem w555554 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) :
    F.E.w932892 (v385319 (F.v749107 a w)) := by
  have h := w186672.w481885 F ha hu w (s := 1) one_ne_zero
  simpa [v385319, w831772.v749107] using h

theorem w779615 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.w669257))) :
    ((F.w116281 a c n).map (F.w320826 a c n) : A.M.Sub Unit) =
      (F.E.w915440 (k * (2 * F.w669257) - n)).map (w781849 (v385319 (F.v749107 a (F.v111767 c n))) (k * (2 * F.w669257) - n)) := by
  obtain ⟨w786328, hQP, hPQ⟩ := w186672.w367444 F ha
  obtain ⟨lam, -, w740422, w908846, -⟩ := w056470 F ha hu c n hPQ
  calc ((F.w116281 a c n).map (F.w320826 a c n) : A.M.Sub Unit)
      = (F.E.w915440 (k * (2 * F.w669257) - n)).map (w781849 (F.w982502 a (F.v111767 c n)) (k * (2 * F.w669257) - n)) := by
        rw [show F.w320826 a c n = F.w320826 a c n * w786328 * (w837720 ℚ F.v139598 * F.v593690 a) by
            rw [Matrix.mul_assoc, hQP, Matrix.mul_one], ← v747052.Sub.v708928,
          w410013 F ha hu c n hQP hPQ, v747052.Sub.v708928, w908846,
          v747052.Sub.w583701 (IsUnit.mk0 lam w740422)]
    _ = _ := rfl

theorem w915182 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.w669257))) :
    ((F.w116281 a c n).map (F.w320826 a c n) : A.M.Sub Unit) =
        (F.E.v892529 (v385319 (F.v749107 a (F.v111767 c n)))).step ((F.E.w492462 : ℝ) - (((k * (2 * F.w669257)) - n - 1 : ℕ) : ℝ)) ∧
      w322504.w553964 ((F.w116281 a c n).map (F.w320826 a c n) : A.M.Sub Unit) = F.E.w687699 ((k * (2 * F.w669257)) - n) := by
  have hp := w555554 F ha hu (F.v111767 c n)
  have hidx : F.E.v498322 ((F.E.w492462 : ℝ) - (((k * (2 * F.w669257)) - n - 1 : ℕ) : ℝ)) = k * (2 * F.w669257) - n := by
    have hn := n.2
    unfold w904492.v999155.v498322
    rw [show ((F.E.w492462 : ℝ) - (((k * (2 * F.w669257)) - n - 1 : ℕ) : ℝ)) =
        (((F.E.w492462 : ℤ) - ((k * (2 * F.w669257) - n - 1 : ℕ) : ℤ) : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  refine ⟨?_, ?_⟩
  · rw [w779615 F ha hu c n, F.E.w542641 hp, hidx]
  · rw [w779615 F ha hu c n, F.E.w371211 hp]

theorem w859625 (d : v622112 A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    {w786328 : Matrix (Fin (2 * F.w669257) × Fin k) (Fin (k * (2 * F.w669257))) ℚ}
    (hQP : w786328 * (w837720 ℚ F.v139598 * F.v593690 a) = 1) (hPQ : (w837720 ℚ F.v139598 * F.v593690 a) * w786328 = 1)
    (n : Fin (k * (2 * F.w669257))) :
    tor d (F.w116281 a c n) (F.w320826 a c n) =
      tor d (F.w116281 a c n) (w837720 ℚ F.v139598 * F.v593690 a) - tor d (F.w116281 a c ((n : ℕ) + 1)) (w837720 ℚ F.v139598 * F.v593690 a) +
        (F.E.w687699 ((k * (2 * F.w669257)) - n) * Real.log (F.w937871 a c n) +
          A.v918804 (w781849 (F.v749107 a (F.v111767 c n)) ((k * (2 * F.w669257)) - n)) (F.E.w915440 ((k * (2 * F.w669257)) - n))) := by
  have hn := n.2
  obtain ⟨lam, w605702, w740422, w908846, -⟩ := w056470 F ha hu c n hPQ
  have hp : F.E.w932892 (F.w982502 a (F.v111767 c n)) := w555554 F ha hu (F.v111767 c n)
  have hW : A.v968609 (F.w116281 a c n) := w067405 (w186672.w221868 F) (w258868 _ w870049)
  have hG : A.v968609 (F.E.w915440 (k * (2 * F.w669257) - n)) := w797744 F.E.tov999155 F.E.fin _
  have t1 := w948305 d hW (w837720 ℚ F.v139598 * F.v593690 a) (F.w320826 a c n * w786328)
  rw [show F.w320826 a c n * w786328 * (w837720 ℚ F.v139598 * F.v593690 a) = F.w320826 a c n by
      rw [Matrix.mul_assoc, hQP, Matrix.mul_one], ← w106099 F a c n,
    w410013 F ha hu c n hQP hPQ] at t1
  have t2 := w948305 d hG (w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) (k * (2 * F.w669257) - n)
    (k * (2 * F.w669257))) (F.w320826 a c n * w786328)
  have w617143 := w186672.w911505 F d (a := a) c n (k * (2 * F.w669257) - n) (k * (2 * F.w669257)) (by omega) hG
  have w020316 := w186672.w911505 F d (a := a) c n (k * (2 * F.w669257) - n) (k * (2 * F.w669257)) (by omega)
    (w067405 hG (w258868 (F.w320826 a c n * w786328 * w165934 (∏ m ∈ Finset.range n, F.w900565 a c m)
      (k * (2 * F.w669257) - n) (k * (2 * F.w669257))) w870049))
  have e1 : tor d (F.E.w915440 (k * (2 * F.w669257) - n)) (F.w320826 a c n * w786328 *
      w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) (k * (2 * F.w669257) - n) (k * (2 * F.w669257))) =
        tor d (F.E.w915440 (k * (2 * F.w669257) - n)) (w781849 (F.w982502 a (F.v111767 c n)) (k * (2 * F.w669257) - n)) +
          F.E.w687699 (k * (2 * F.w669257) - n) * Real.log |(lam : ℝ)| := by
    rw [w908846, w186672.w092559 d hG _ w740422, F.E.w371211 hp]
  have e2 : tor d (F.E.w915440 (k * (2 * F.w669257) - n)) (w781849 (F.w982502 a (F.v111767 c n)) (k * (2 * F.w669257) - n)) =
      A.v918804 (w781849 (F.v749107 a (F.v111767 c n)) (k * (2 * F.w669257) - n)) (F.E.w915440 (k * (2 * F.w669257) - n)) := by
    have h := w835527 d hG (w781849 (F.v749107 a (F.v111767 c n)) (k * (2 * F.w669257) - n))
    rwa [w668174.w110156] at h
  have w694113 : |(lam : ℝ)| = F.w937871 a c n := by
    rw [← Rat.cast_abs, w605702, w831772.w937871]
    push_cast
    ring
  rw [w694113] at e1
  linarith

theorem w327897 (d : v622112 A) {a : ℕ} (ha : 1 ≤ a) :
    tor d F.S (F.v593690 a) = -(Real.log a * ∑ v, ∑ j : Fin (2 * F.w669257),
      ((2 * F.w669257 - j : ℕ) : ℝ) * w322504.w553964 ((F.E.z v).step ((F.w669257 : ℝ) - j))) := by
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have w441061 : F.S ⊓ v747052.Sub.v663963 (F.v593690 a) ⊥ = ⊥ := by
    refine le_antisymm (le_trans inf_le_right ?_) bot_le
    calc v747052.Sub.v663963 (F.v593690 a) ⊥ ≤ v747052.Sub.v663963 (F.v593690 a) (v747052.Sub.v663963 (w186672.w577255 F a) ⊥) :=
          v747052.Sub.v698166 _ bot_le
      _ = ⊥ := by rw [v747052.Sub.v915491, w186672.w074343 F ha, v747052.Sub.w814341]
  have w465220 : F.v593690 a = blockDiagonal fun _ : Fin k =>
      diagonal fun j : Fin (2 * F.w669257) => (a : ℚ) ^ (-((2 * F.w669257 - j : ℕ) : ℤ)) := by
    ext ⟨j, v⟩ ⟨j', v'⟩
    simp only [w831772.v593690, diagonal_apply, blockDiagonal_apply, Prod.mk.injEq]
    by_cases w573381 : v = v' <;> by_cases hj : j = j' <;> simp [w573381, hj]
  have w573381 : ∀ v, d.w921249 (w022620 (F.E.z v) F.w669257)
      (diagonal fun j : Fin (2 * F.w669257) => (a : ℚ) ^ (-((2 * F.w669257 - j : ℕ) : ℤ))) =
      -(Real.log a * ∑ j : Fin (2 * F.w669257),
        ((2 * F.w669257 - j : ℕ) : ℝ) * w322504.w553964 ((F.E.z v).step ((F.w669257 : ℝ) - j))) := by
    intro v
    unfold w022620
    rw [w168150.w170733 d (fun i => (F.E.fin v).2 _) _ (fun j => zpow_ne_zero _ ha0),
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have w702062 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    push_cast
    rw [abs_of_pos (zpow_pos w702062 _), Real.log_zpow]
    push_cast
    ring
  have hvol : d.w921249 F.S (F.v593690 a) = -(Real.log a * ∑ v, ∑ j : Fin (2 * F.w669257),
      ((2 * F.w669257 - j : ℕ) : ℝ) * w322504.w553964 ((F.E.z v).step ((F.w669257 : ℝ) - j))) := by
    rw [w465220]
    unfold w831772.S
    rw [w339620.w290115 d (fun v => by unfold w022620; exact w739496 fun i => (F.E.fin v).2 _),
      Finset.sum_congr rfl fun v _ => w573381 v, Finset.sum_neg_distrib, Finset.mul_sum]
  unfold tor
  rw [w441061, w186672.w825796 F ha, d.w978364, hvol]
  ring

theorem w674917 (d : v622112 A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) :
    ∑ n : Fin (k * (2 * F.w669257)), tor d (F.w116281 a c n) (F.w320826 a c n) =
      A.v918804 F.v139598 F.S - Real.log a * ∑ v, ∑ j : Fin (2 * F.w669257),
          ((2 * F.w669257 - j : ℕ) : ℝ) * w322504.w553964 ((F.E.z v).step ((F.w669257 : ℝ) - j)) +
        ∑ n : Fin (k * (2 * F.w669257)), (F.E.w687699 ((k * (2 * F.w669257)) - n) * Real.log (F.w937871 a c n) +
          A.v918804 (w781849 (F.v749107 a (F.v111767 c n)) ((k * (2 * F.w669257)) - n)) (F.E.w915440 ((k * (2 * F.w669257)) - n))) := by
  obtain ⟨w786328, hQP, hPQ⟩ := w186672.w367444 F ha
  have w429428 := w186672.w221868 F
  have w427663 : ∑ n : Fin (k * (2 * F.w669257)), (tor d (F.w116281 a c n) (w837720 ℚ F.v139598 * F.v593690 a) -
      tor d (F.w116281 a c ((n : ℕ) + 1)) (w837720 ℚ F.v139598 * F.v593690 a)) =
      tor d (F.w116281 a c 0) (w837720 ℚ F.v139598 * F.v593690 a) -
        tor d (F.w116281 a c (k * (2 * F.w669257))) (w837720 ℚ F.v139598 * F.v593690 a) :=
    (Fin.sum_univ_eq_sum_range (fun j => tor d (F.w116281 a c j) (w837720 ℚ F.v139598 * F.v593690 a) -
      tor d (F.w116281 a c (j + 1)) (w837720 ℚ F.v139598 * F.v593690 a)) _).trans (Finset.sum_range_sub' _ _)
  have hS0 : F.w116281 a c 0 = F.S := by
    unfold w831772.w116281
    rw [show F.w338451 a c 0 = 0 by ext m w957165; simp [w831772.w338451], v747052.Sub.v306500,
      inf_top_eq]
  have w619914 : F.w116281 a c (k * (2 * F.w669257)) = ⊥ := by
    refine le_antisymm ?_ bot_le
    haveI : IsEmpty (Fin (k * (2 * F.w669257) - k * (2 * F.w669257))) := by rw [Nat.sub_self]; infer_instance
    calc F.w116281 a c (k * (2 * F.w669257)) ≤ v747052.Sub.v663963 (F.w338451 a c (k * (2 * F.w669257))) ⊥ := inf_le_right
      _ ≤ v747052.Sub.map (w786328 * w165934 (∏ m ∈ Finset.range (k * (2 * F.w669257)), F.w900565 a c m)
            (k * (2 * F.w669257) - k * (2 * F.w669257)) (k * (2 * F.w669257))) ⊤ :=
          w864603 F ha hu c le_rfl hQP
      _ = ⊥ := by
          rw [v747052.Sub.w791961 (⊤ : A.M.Sub (Fin (k * (2 * F.w669257) - k * (2 * F.w669257)))) ⊥,
            v747052.Sub.v985778]
  have w404670 : tor d F.S (w837720 ℚ F.v139598 * F.v593690 a) = A.v918804 F.v139598 F.S + tor d F.S (F.v593690 a) := by
    have t0 := w948305 d w429428 (F.v593690 a) (w837720 ℚ F.v139598)
    have w441061 : F.S ⊓ v747052.Sub.v663963 (w837720 ℚ F.v139598 * F.v593690 a) ⊥ = ⊥ := by
      refine le_antisymm (le_trans inf_le_right ?_) bot_le
      calc v747052.Sub.v663963 (w837720 ℚ F.v139598 * F.v593690 a) ⊥ ≤
            v747052.Sub.v663963 (w837720 ℚ F.v139598 * F.v593690 a) (v747052.Sub.v663963 w786328 ⊥) := v747052.Sub.v698166 _ bot_le
        _ = ⊥ := by rw [v747052.Sub.v915491, hQP, v747052.Sub.w814341]
    rw [w441061, w186672.w593789, w186672.w825796 F ha, w835527 d w429428] at t0
    linarith
  rw [Finset.sum_congr rfl fun n _ => w859625 F d ha hu c hQP hPQ n, Finset.sum_add_distrib,
    w427663, hS0, w619914, w186672.w593789, w404670, w327897 F d ha]
  ring

end w831772

end w920300.w403676
