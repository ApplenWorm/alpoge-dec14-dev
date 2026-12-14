import P.M26840

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w157254
open Matrix Finset w581521.L w421579 w820644
section
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] {h y z : w295602 n K} {g : GL (Fin n) K} {i j : ℤ}
theorem w620866 (o : i ≤ j) : lo L h i ≤ lo L h j := iSup₂_le fun _ p _ => w535509 (p.trans o)
theorem w938762 (p : y ∈ lo L h i) (q : z ∈ lo L h j) : ad L K y *ᵥ z ∈ lo L h (i + j) :=
  v347767 (ad L K · *ᵥ z ∈ _) (by simp [w611040]) (fun x y p q => by rw [w512220, add_mulVec]; exact add_mem p q) (fun _ a y p =>
    v347767 (ad L K y *ᵥ · ∈ _) (by simp) (fun x z p q => mulVec_add (ad L K y) x z ▸ add_mem p q)
      (fun _ b _ q => w535509 (add_le_add a b) (w497292 p q)) q) p
theorem w018129 [CharZero K] (e : w213904 L y g) (p : y ∈ lo L h j) (o : j ≤ 0) (q : z ∈ lo L h i) : g.1 *ᵥ z - z ∈ lo L h (j + i) := by
  have k : ∀ w ∈ lo L h (j + i), ad L K y *ᵥ w ∈ lo L h (j + i) := fun w m => w620866 (by omega) (w938762 p m)
  simpa [sub_add] using add_mem (w233903 e _ k (k _ (w938762 p q))) (w938762 p q)
end
theorem w497599 {n l : ℕ} [Fact l.Prime] (g : w872068 n l) : ∃ i : ℕ, w488775 (w972854 l) (l ^ i) g := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ‖fun i j => (g.1 i j, g⁻¹.1 i j)‖ (Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt : (1 : ℝ) < l)
  have k := fun i j => ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (g.1 i j, g⁻¹.1 i j)) i)).trans hi.le
  exact ⟨i, fun i j => (norm_fst_le _).trans (k i j), fun i j => (norm_snd_le _).trans (k i j)⟩

set_option maxHeartbeats 800000 in
theorem w457624 (w217802 : w643235) (w454723 : w681509) (w361913 : w618805) : w296086 := by
  intro c
  obtain ⟨w823596, w787023⟩ := w580912 w217802 c
  obtain ⟨_, w611388⟩ := w611388 w454723 c
  obtain ⟨w217210, w454723⟩ := w454723 c
  refine ⟨0, fun C _ => ⟨w823596 + 3 + 2 * w217210, fun n L l _ a β B δ w t d hB u ⟨sl, _, hu, hs⟩ => ?_⟩⟩
  obtain ⟨w391106, w787023⟩ := w787023 d.ok.1
  obtain ⟨π, p1, p2⟩ := w611388 d
  obtain ⟨-, -, w367924, w419881, m, hm⟩ := d.ty.1.two hB
  have w109547 : ∀ {i y}, y ∈ wt L d.x i → t⁻¹.1 *ᵥ y = _ := fun m => (congrArg (·⁻¹.1 *ᵥ _) (d.tt.2.1 hB)).trans (w712776 d m)
  have w148793 := w590972 d d.tt.1.1 d.tt.1.2
  have l1 : (1 : ℝ) ≤ l := pow_one (l : ℝ) ▸ v023688 1
  have w779527 : ∀ y y', d.e *ᵥ y = y → d.e *ᵥ y' = y' → d.e *ᵥ ad L _ y *ᵥ y' = ad L _ y *ᵥ y' := fun y y' p p' => by
    rw [mulVec_mulVec, ← (d.ty.1.w319400.2.2 y p).1, ← mulVec_mulVec, p']
  have w204465 : ∀ y ∈ lo L d.h (-1), d.e *ᵥ y = y → y ∈ wt L d.h (-m) ∧ (m = 0 → y = 0) := fun y p q => q ▸
    v347767 (fun y => d.e *ᵥ y ∈ wt L d.h (-m) ∧ (m = 0 → d.e *ᵥ y = 0)) (by simp) (fun x y p q => mulVec_add d.e x y ▸
      ⟨add_mem p.1 q.1, fun o => by rw [p.2 o, q.2 o, add_zero]⟩) (fun j o y p => by
        by_cases z : d.e *ᵥ y = 0
        · exact ⟨z ▸ zero_mem _, fun _ => z⟩
        have k := w311310 (d.ty.1.w319400.2.2 _ d.ty.1.mem.1).1.symm p
        obtain rfl := (hm _ j (by rw [mulVec_mulVec, d.ty.1.w319400.1]) k z).resolve_left (by omega)
        rw [abs_of_neg (by omega), neg_neg]
        exact ⟨k, by omega⟩) p
  have w085426 : ∀ y ∈ lo L d.h (-1), ∀ y' ∈ lo L d.h (-1), d.e *ᵥ y = y → d.e *ᵥ y' = y' → ad L _ y *ᵥ y' = 0 := fun y p y' p' q q' =>
    by_contra fun z => z (by
      rw [(w204465 y' p' q').2 ((hm _ _ (w779527 y y' q q') (w497292 (w204465 y p q).1 (w204465 y' p' q').1) z).elim (by omega) fun o => by
        rcases abs_cases (-m + -m) with k | k <;> omega), mulVec_zero])
  obtain ⟨y, w223984, y2, w501625, w822701⟩ : ∃ y ∈ lo L d.h (-1), d.e *ᵥ y = y ∧ v080436 (w972854 l) 1 y ∧ w213904 L y u := hu ▸
    List.prod_induction (fun u => ∃ y ∈ lo L d.h (-1), d.e *ᵥ y = y ∧ v080436 (w972854 l) 1 y ∧ w213904 L y u)
      (fun _ _ ⟨y, a1, a2, a3, w560602⟩ ⟨y', w747348, w583709, w462446, w810668⟩ => ⟨_, add_mem a1 w747348, by rw [mulVec_add, a2, w583709], a3.add w462446,
        w958366 w560602 w810668 (w085426 y a1 y' w747348 a2 w583709)⟩) ⟨0, zero_mem _, mulVec_zero _, fun _ => by simp, w908886⟩ fun g q => by
      obtain ⟨_, ⟨⟨y, rfl⟩, w223984⟩, y2, w501625⟩ := hs g q
      exact ⟨_, neg_neg d.h ▸ w223984, (mulVec_mulVec y d.e d.e).trans (congrArg (· *ᵥ y) d.ty.1.w319400.1),
        w737385 y2 (inv_le_one_of_one_le₀ (v023688 _)), w501625⟩
  have st : ∀ s, s ∈ MulAction.stabilizer (w872068 n l) (↑(u * t) : w872068 n l ⧸ d.K') ↔ (u * t)⁻¹ * (s * (u * t)) ∈ d.K' := fun s =>
    eq_comm.trans QuotientGroup.eq
  intro S
  have w236842 : ∀ s ∈ S, w488775 (w972854 l) (l ^ (2 * w217210 * β)) (t⁻¹ * s * t) := by
    choose ρ _ r2 w080042 using fun k => w454723 _ L _ _ _ d.ok.1 d.h d.ty.1.w084346.1 (d.w236842.1 _ (by simp)) {k}
    have û := w391106 y u t d.tt.1.1 w822701
    have ŷ := w454697 (w132691 (inv_mem d.tt.1.1) (inv_mem w148793.1)) w223984
    obtain ⟨X, hX⟩ := v477196 û.1
    have w260837 := (hX (0 - 1)).1
    rw [← (hX 0).2, w623490 (hX 0).1 (g' := 1) (by rw [zero_smul]; exact w908886), w623490 (hX 1).1 (g' := t⁻¹ * u * t) (by rwa [one_smul]), mul_one] at w260837
    have : ∀ s ∈ S, w779333 (w972854 l) (l ^ (2 * w217210 * β)) (t⁻¹ * s * t).1 := fun s k i j => by
      have f := w132691 (mul_mem (mul_mem (inv_mem d.tt.1.1) k.1.1) d.tt.1.1)
        (mul_mem (mul_mem (inv_mem w148793.1) (w590972 d k.1.1 k.1.2).1) w148793.1)
      rw [show (t⁻¹ * s * t).1 = ∑ i ∈ Icc (-c : ℤ) c, ρ i * ((u * t)⁻¹ * (s * (u * t))).1 * ρ i from v989340 d.ty.1.w084346.1 fun i o v p => by
        have q := w454697 f (w018129 û ŷ (by omega) (w535509 le_rfl p))
        have q' := add_mem (w018129 w260837 (Submodule.smul_mem _ _ ŷ) (by omega) (add_mem (w620866 (by omega) q)
          (w535509 le_rfl (w311310 f p)))) q
        rw [mulVec_sub, sub_add_cancel, sub_add_sub_cancel] at q'
        have := v347767 (ρ i *ᵥ · = 0) (mulVec_zero _) (fun x y p q => by rw [mulVec_add, p, q, add_zero])
          (fun j o y p => (w080042 i j y p).2 (by rintro rfl; omega)) q'
        rw [mulVec_sub, (w080042 i i _ (w311310 f p)).1 rfl, sub_eq_zero] at this
        rw [sum_mulVec, sum_eq_single i (fun k _ o => by rw [← mulVec_mulVec, (w080042 k i v p).2 o.symm, mulVec_zero])
          fun k => (k (mem_Icc.2 o)).elim, ← mulVec_mulVec, (w080042 i i v p).1 rfl, ← this, ← mulVec_mulVec, mulVec_mulVec v,
          mulVec_mulVec v, ← Units.val_mul, ← Units.val_mul]
        congr 3
        group, Matrix.sum_apply]
      exact v660036 _ (by positivity) fun q _ => (((r2 q).mul ((st s).1 k.2).1.2.1.1 (by positivity) one_pos.le).mul (r2 q)
        (by positivity) (by positivity) i j).trans_eq (by ring)
    exact fun s k => ⟨this s k, by simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using this _ (inv_mem k)⟩
  refine ⟨?_, fun s k => w765703.w006661 (w236842 s k) (w534932 (Nat.mul_le_mul_right _ (by omega)))⟩
  obtain ⟨s, j₀, e1, e2⟩ := w602364 (w972854 l) (y := d.F) fun z => d.ty.1.mem.2.2.2.2.2 (by
    have := w839319.1 (d.ty.1.two hB).2.1
    rw [← w419881, z, mulVec_zero, w611040, zero_mulVec] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (by norm_num))
  have w214145 : d.e *ᵥ s • d.F = s • d.F := by rw [mulVec_smul, d.ty.1.mem.2.2.1]
  have w620216 := (wt L d.h 0).smul_mem s d.ty.1.w084346.2.2.2.2
  replace w367924 := (wt L d.x (-2)).smul_mem s w367924
  generalize s • d.F = F at e1 e2 w214145 w620216 w367924
  obtain ⟨X, hX⟩ := v477196 (w931420 d.ty.1.w084346.2.1 w367924 (by omega))
  have w710034 : ad L _ F *ᵥ y ∈ wt L d.x (-1) := by
    rw [← one_mulVec y, ← p1, sum_mulVec, mulVec_sum]
    refine sum_mem fun k _ => ?_
    by_cases z : ad L _ F *ᵥ π k *ᵥ y = 0
    · exact z ▸ zero_mem _
    obtain ⟨r1, r2, w080042⟩ := (p2 k).2 y
    have m0 : -m ≠ 0 := fun o => z (by rw [(w204465 y w223984 y2).2 (by omega), mulVec_zero, mulVec_zero])
    have q := abs_le.1 (d.ty.1.w692204 _ _ _ (r2 y2) (w080042 _ (w204465 y w223984 y2).1) r1 (fun o => z (by rw [o, mulVec_zero])) m0).1
    have q' := abs_le.1 (d.ty.1.w692204 _ _ _ (w779527 _ _ w214145 (r2 y2)) (w497292 w620216 (w080042 _ (w204465 y w223984 y2).1)) (w497292 w367924 r1) z (by omega)).1
    exact (show -2 + k = -1 by omega) ▸ w497292 w367924 r1
  obtain ⟨Y, hY⟩ := v477196 (w931420 d.ty.1.w084346.2.1 w710034 (by omega))
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (l : ℚ_[l]) ^ ((w823596 * β + β : ℕ) - a : ℤ) := ⟨_, rfl⟩
  have w702372 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have w067778 : ∀ (j : ℕ) (k : ℤ) z g, k ≤ -1 → z ∈ wt L d.x k → d.e *ᵥ z = z → v080436 (w972854 l) 1 z → w213904 L ((j * σ) • z) g →
      t⁻¹ * g * t ∈ d.K' := fun j k z g o p q r e => by
    have := w303567 d le_rfl (w787023 _ _ β (w391106 _ g t d.tt.1.1 e) (by
      rw [mulVec_smul, w109547 p, smul_smul, hσ, mul_assoc, ← zpow_add₀ w702372, ← mul_one (_⁻¹ : ℝ)]
      refine w382853 ?_ r
      rw [map_mul, w110838, ← zpow_natCast, ← _root_.zpow_neg]
      exact (mul_le_of_le_one_left (by positivity) (w953110 _ j)).trans (zpow_le_zpow_right₀ l1 (by nlinarith))))
    exact ⟨this, w273201 (norm_nonneg _) this (mul_mem (mul_mem (inv_mem w148793.2) (w746138 d e (by rw [mulVec_smul, q])).2.2.1) w148793.2)⟩
  have w581521 : ∀ j : ℕ, X (j * σ) ∈ S := fun j => by
    have e := (hX (j * σ)).1
    have k := w391106 y u _ (inv_mem (w144116 e)) w822701
    rw [inv_inv, w325419 e (by
      rw [w758509, smul_mulVec, smul_mulVec, mulVec_smul, w935412 d.ty.1.w084346.2.1 (w497292 w367924 w710034) (by norm_num), smul_zero, smul_zero]),
      w758509, smul_mulVec] at k
    have := w623490 k (w958366 w822701 (hY (j * σ)).1 (by
      rw [mulVec_smul, w085426 y w223984 _ (zero_add (-1 : ℤ) ▸ w938762 (w535509 le_rfl w620216) w223984) y2 (w779527 _ _ w214145 y2), smul_zero]))
    refine ⟨⟨w144116 e, ((w746138 d e (by rw [mulVec_smul, w214145])).2.2.2 (Submodule.smul_mem _ _ w620216)).2⟩, (st _).2 ?_⟩
    rw [← mul_assoc (X _), mul_inv_eq_iff_eq_mul.1 this]
    simpa [mul_assoc] using mul_mem (w067778 j _ _ _ le_rfl w710034 (w779527 _ _ w214145 y2) (one_mul (1 : ℝ) ▸ (w265183 _ L one_pos.le e2).v821038 w501625
      one_pos.le one_pos.le) (hY _).1) (w067778 j _ _ _ (by omega) w367924 w214145 e2 e)
  obtain ⟨i, hi⟩ := w497599 t
  obtain ⟨T, -, hT⟩ := w361913 _ L l (i + 2 * w217210 * β + i) β
  have : Finite (S ⧸ (w513889 L l).subgroupOf S) := (Subgroup.index_ne_zero_iff_finite).1 (v498322 S.subtype (w513889 L l) T fun s => (hT s s.2.1.1 (by
    have := w267958 (w267958 hi (w236842 s s.2) (by positivity) (by positivity)) ⟨hi.2, hi.1⟩ (by positivity) (by positivity)
    rwa [← pow_add, ← pow_add, show t * (t⁻¹ * s * t) * t⁻¹ = s by group] at this)).imp fun _ k => ⟨k.1, w303567 d le_rfl k.2⟩).1
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective (fun j : Fin (l ^ (a - (w823596 + 3 + 2 * w217210) * β)) =>
    ((⟨_, w581521 j⟩ : S) : S ⧸ (w513889 L l).subgroupOf S)) fun j' j e => Fin.ext (w200438 j.2 j'.2 (p := (w823596 + 3) * β)
      (Nat.mul_le_mul_right _ (by omega)) ?_).symm))
  · rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (by omega)
  have k : (X ((j' : ℕ) * σ))⁻¹ * X ((j : ℕ) * σ) ∈ w513889 L l :=
    Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq (s := (w513889 L l).subgroupOf S) (a := ⟨_, w581521 j'⟩) (b := ⟨_, w581521 j⟩)).1 e)
  have w698452 := d.w236842.1 d.x (by simp)
  have w409063 : ∀ r : ℚ_[l], ad L _ (r • F) *ᵥ d.x = (r * (2 : ℕ)) • F := fun r => by
    rw [w758509, smul_mulVec, w605519, w839319.1 w367924, ← neg_smul, smul_smul]; norm_num
  rw [(hX _).2] at k
  have := (w795944 w698452).add (one_mul ((l : ℝ) ^ β) ▸ ((w492113 (norm_nonneg _)).1 k).2.1.1.v821038 w698452 one_pos.le (by positivity)) j₀
  rw [w325419 (hX _).1 (by rw [w409063, w758509, smul_mulVec, mulVec_smul, w567354, smul_zero, smul_zero]), neg_add_cancel_left, w409063,
    Pi.smul_apply, e1, smul_eq_mul, mul_one, ← sub_mul, map_mul, map_mul, hσ, w110838, neg_sub, zpow_sub₀ (one_pos.trans_le l1).ne',
    zpow_natCast, zpow_natCast] at this
  have p : ∀ k, (0 : ℝ) < l ^ k := fun k => one_pos.trans_le (v023688 k)
  have := (mul_le_mul_of_nonneg_left (w074350 d (k := 2) (by omega) 2 ⟨1, rfl⟩) (mul_nonneg ((w972854 l).ν.nonneg _)
    (div_pos (p _) (p _)).le)).trans this
  rw [mul_inv_le_iff₀ (p _), ← mul_div_assoc, div_le_iff₀ (p _), ← pow_add, ← pow_add] at this
  exact this.trans (w534932 (by linarith))

end w581521.w608183.w157254
