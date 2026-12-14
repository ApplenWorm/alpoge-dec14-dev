import P.M62776
import P.M44436
import P.M26560

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w157254
open Matrix Finset w581521.L w421579 w820644
theorem w902019 [w399838.T.Sc] (de : w581521.w608183.T.w024916) (w217802 : w581521.w608183.T.w643235) (w454723 : w581521.w608183.T.w681509) : w581521.w608183.T.w179579 := by
  intro c
  obtain ⟨C₀, de⟩ := de c
  obtain ⟨w823596, w787023⟩ := w848386 w217802 c
  obtain ⟨w217210, w611388⟩ := w305704 w454723 c
  refine ⟨C₀ + 2 * (w823596 + w217210 + 2), fun C hC => ?_⟩
  obtain ⟨_, de⟩ := de C (by omega)
  refine ⟨w823596 + C + 4 + w217210, fun n L l _ a β B δ w t d hB => ?_⟩
  replace de := de n L l a β B δ w t d
  obtain ⟨w391106, w787023⟩ := w787023 d.ok.1
  obtain ⟨π, p1, p2⟩ := w611388 d
  obtain ⟨s, j₀, e1, e2⟩ := w602364 (w972854 l) d.ty.1.mem.2.2.2.2.2
  have w274090 : d.e *ᵥ s • d.E = s • d.E := by rw [mulVec_smul, d.ty.1.mem.2.1]
  have w730869 := (wt L d.h 0).smul_mem s d.ty.1.w084346.2.2.2.1
  have w926895 := (wt L d.x 1).smul_mem s (d.ty.1.one hB)
  generalize s • d.E = E at e1 e2 w274090 w730869 w926895
  obtain ⟨X, hX⟩ := v477196 (w931420 d.ty.1.w084346.2.1 w926895 one_ne_zero)
  have l1 : (1 : ℝ) ≤ l := pow_one (l : ℝ) ▸ v023688 1
  have w277002 : (0 : ℝ) ≤ l ^ β := by positivity
  obtain ⟨hb, be, -, w683657⟩ := d.w236842
  have K' : ∀ g ∈ w513889 L l, g ∈ v817048 d.h' → g ∈ d.K' := fun g m f => ⟨m, w273201 (norm_nonneg _) m f⟩
  have w763171 : ∀ j : ℕ, X (j * l ^ (w823596 * β + C * β)) ∈ d.P C := fun j => by
    obtain ⟨v1, v2, v3, w490815⟩ := w746138 d (hX (j * l ^ (w823596 * β + C * β))).1 (by rw [mulVec_smul, w274090])
    have := w787023 _ _ (C * β) (hX (j * l ^ (w823596 * β + C * β))).1 (mul_one ((l : ℝ) ^ (w823596 * β + C * β))⁻¹ ▸ w382853 (by
      rw [map_mul, ← zpow_natCast, w110838, _root_.zpow_neg, zpow_natCast]
      exact mul_le_of_le_one_left (by positivity) (w953110 _ j)) e2)
    exact ⟨⟨⟨⟨this, v1⟩, v2⟩, w273201 (by positivity) this (w490815 (Submodule.smul_mem _ _ w730869)).1⟩, w273201 (by positivity) this v3⟩
  have z := d.ty.1.mem.2.2.2.1
  have w221971 : d.e *ᵥ d.e *ᵥ d.x = d.e *ᵥ d.x := by rw [mulVec_mulVec, d.ty.1.w319400.1]
  have x0 : d.e *ᵥ d.x ∈ wt L d.x 0 := w839319.2 (by
    rw [mulVec_mulVec, ← w379932, ← mulVec_mulVec, w567354, mulVec_zero, Int.cast_zero, zero_smul])
  have w899870 : ∀ s, (X s).1 *ᵥ d.e *ᵥ d.x = d.e *ᵥ d.x - s • E := fun s => by
    have : ad L _ (s • E) *ᵥ d.e *ᵥ d.x = -(s • E) := by
      rw [w758509, smul_mulVec, mulVec_mulVec, (d.ty.1.w319400.2.2 E w274090).1, ← mulVec_mulVec, w605519, w839319.1 w926895, Int.cast_one, one_smul,
        mulVec_neg, w274090, smul_neg]
    rw [w325419 (hX s).1 (by rw [this, mulVec_neg, w567354, neg_zero]), this, sub_eq_add_neg]
  have sep : ∀ j ∈ range (l ^ (a - (w823596 + C + 4 + w217210) * β)), ∀ j' ∈ range (l ^ (a - (w823596 + C + 4 + w217210) * β)), ∀ g : w872068 n l,
      g.1 * d.e = d.e → (X (j' * l ^ (w823596 * β + C * β)) * t)⁻¹ * g * (X (j * l ^ (w823596 * β + C * β)) * t) ∈ w513889 L l → j = j' :=
    fun j m j' m' g ge k => by
    have := (w267958 (w267958 w683657 ((w492113 (norm_nonneg _)).1 k).2.1 w277002 one_pos.le) ⟨w683657.2, w683657.1⟩ (by positivity) w277002).1.v821038
      (be.v821038 (hb d.x (by simp)) w277002 w277002) (by positivity) (by positivity)
    rw [show ∀ t₀ A A' : w872068 n l, t₀⁻¹ * t * ((A' * t)⁻¹ * g * (A * t)) * (t₀⁻¹ * t)⁻¹ = t₀⁻¹ * (A'⁻¹ * (g * (A * t₀))) from
      fun _ _ _ => by group] at this
    simp only [Units.val_mul, ← mulVec_mulVec, d.tt.2.2 0 _ x0, mul_zero, zpow_zero, one_smul] at this
    rw [show g.1 *ᵥ (X _).1 *ᵥ d.e *ᵥ d.x = (X _).1 *ᵥ d.e *ᵥ d.x by
      rw [w899870, ← w274090, ← mulVec_smul, ← mulVec_sub, mulVec_mulVec, ge], mulVec_mulVec _ (X _)⁻¹.1, ← Units.val_mul, (hX _).2, w899870,
      mulVec_sub, mulVec_smul, w712776 d x0, w712776 d w926895, mul_zero, neg_zero, zpow_zero, one_smul, smul_smul] at this
    have := (w737385 (be.v821038 (hb d.x (by simp)) w277002 w277002) (le_mul_of_one_le_left (by positivity) (by
      rw [mul_one, ← pow_add]; exact v023688 _))).add (w795944 this) j₀
    rw [← sub_eq_add_neg, sub_sub_cancel, Pi.smul_apply, e1, smul_eq_mul, mul_one, mul_one, ← sub_mul, map_mul, map_mul,
      ← zpow_natCast (l : ℚ_[l]), w110838, w110838, neg_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, mul_right_comm,
      mul_inv_le_iff₀ (by positivity)] at this
    exact w200438 (mem_range.1 m) (mem_range.1 m') (p := (w823596 + C + 4) * β) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      (this.trans_eq (by ring))
  have tb : ∀ (M : w427199 n ℚ_[l]) (f : ℤ → ℤ), (∀ k ∈ Icc (-2 : ℤ) 2, -f k ≤ (2 * a : ℕ)) → (∀ i, ∀ y ∈ wt L d.x i, M *ᵥ y =
      (l : ℚ_[l]) ^ f i • y) → w779333 (w972854 l) (l ^ (2 * a) * l ^ (w217210 * β)) M := fun M f h k i j => by
    rw [← mul_one M, ← p1, mul_sum, Matrix.sum_apply]
    refine v660036 _ (by positivity) fun q m => ?_
    rw [show M * π q = (l : ℚ_[l]) ^ f q • π q from w231635 fun y => by rw [← mulVec_mulVec, k q _ ((p2 q).2 y).1, smul_mulVec]]
    exact w382853 (x := π q i) (by rw [w110838, ← zpow_natCast]; exact zpow_le_zpow_right₀ l1 (h q m)) ((p2 q).1 i) j
  have w148793 := w590972 d d.tt.1.1 d.tt.1.2
  classical
  refine ⟨l ^ (a - (w823596 + C + 4 + w217210) * β), ⟨⟨inf_le_left, fun g m => w303567 d (Nat.le_mul_of_pos_left _ (by omega)) m.1.1.1.1,
    fun g m => ⟨w303567 d (le_add_left (Nat.le_mul_of_pos_left _ (by omega))) m, w181168 (by positivity)
      (w530722 (by positivity) (w205010 (by omega)) m)⟩, d.tt.1.1, ?_⟩, ⟨{↑(1 : w872068 n l)}, (card_singleton _).le, fun k m o ho =>
      mem_singleton.2 ((congrArg (k • ·) (mem_singleton.1 ho)).trans (QuotientGroup.eq.2 (by
        simpa using K' k m.1 (w590972 d m.1.1 m.2).2))), fun k m => ?_⟩, (range _).image fun j : ℕ => X (j * l ^ (w823596 * β + C * β)),
    (card_image_of_injOn fun j m j' m' e => sep j m j' m' 1 (one_mul _) (by
      rw [show X _ = X _ from e, mul_one, inv_mul_cancel]; exact one_mem _)).trans (card_range _), forall_mem_image.2 fun j m =>
    ⟨w763171 j, ⟨_, inv_mem (Subgroup.subset_closure ⟨_, (hX _).1⟩), by
      rw [inv_mul_cancel_right, inv_mul_cancel]; exact one_mem _⟩, forall_mem_image.2 fun j' m' g _ ge k => by
        rw [sep j m j' m' g ge k]⟩⟩, by rw [← pow_add]; exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (by omega)⟩
  · have := w267958 (g := d.t₀) ⟨tb _ _ (fun k m => by push_cast; nlinarith [mem_Icc.1 m]) d.tt.2.2,
      tb _ _ (fun k m => by push_cast; nlinarith [mem_Icc.1 m]) fun _ _ => w712776 d⟩ w683657 (by positivity) w277002
    rw [mul_inv_cancel_left, ← pow_add, ← pow_add] at this
    exact w765703.w006661 this (w534932 (by nlinarith only [Nat.zero_le ((w823596 + C + 3) * β)]))
  obtain ⟨m, hm, u, ⟨sl, -, rfl, hs⟩, w456038⟩ := de k m
  have : t⁻¹ * sl.prod * t ∈ d.K' := by
    refine (fun h : sl.prod ∈ d.K'.comap (MulAut.conj t⁻¹).toMonoidHom => by simpa using h) (list_prod_mem fun g q => ?_)
    obtain ⟨y, ⟨⟨y, rfl⟩, w223984⟩, y2, w501625⟩ := hs g q
    rw [neg_neg] at w223984
    change d.e *ᵥ y ∈ _ at w223984
    have w445233 : ∀ y, d.e *ᵥ d.e *ᵥ y = d.e *ᵥ y := fun y => by rw [mulVec_mulVec, d.ty.1.w319400.1]
    have : t⁻¹ * g * t ∈ d.K' := K' _ (w303567 d le_rfl (w787023 _ _ β (w391106 _ g t d.tt.1.1 w501625) (by
      have : v080436 (w972854 l) (1 * (l ^ (w217210 * β) * ((l : ℝ) ^ (C / 2 * β))⁻¹)) (d.t₀⁻¹.1 *ᵥ d.e *ᵥ y) := fun i => by
        rw [← one_mulVec (d.e *ᵥ y), ← p1, sum_mulVec, mulVec_sum, Finset.sum_apply]
        refine v660036 _ (by positivity) fun q _ => ?_
        rw [w712776 d ((p2 q).2 _).1]
        rcases le_or_gt q 0 with o | o
        · exact w382853 (by rw [w110838]; exact zpow_le_one_of_nonpos₀ l1 (by nlinarith)) ((p2 q).1.v821038 y2 (by positivity) (by positivity)) i
        · rw [← w445233, v347767 (fun y => π q *ᵥ d.e *ᵥ y = 0) (by simp) (fun x y p p' => by rw [mulVec_add, mulVec_add, p, p', add_zero])
            (fun j o' y m => by_contra fun z => by
              obtain ⟨r1, r2, w080042⟩ := (p2 q).2 (d.e *ᵥ y)
              have := (d.ty.1.w692204 _ j q (r2 (w445233 y)) (w080042 j (w311310 (d.ty.1.w319400.2.2 _ d.ty.1.mem.1).1.symm m)) r1 z (by omega)).2 hB
              nlinarith) w223984]
          simp; positivity
      have := w683657.2.v821038 this w277002 (by positivity)
      rw [mulVec_mulVec, ← Units.val_mul, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_right] at this
      refine w737385 this ?_
      rw [one_mul, ← mul_assoc, ← pow_add, mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity), ← pow_add]
      exact w534932 (by nlinarith only [Nat.mul_le_mul_right β (by omega : w823596 + w217210 + 2 ≤ C / 2)]))))
      (mul_mem (mul_mem (inv_mem w148793.2) (w746138 d w501625 (w445233 y)).2.2.1) w148793.2)
    simpa using this
  have := mul_mem this w456038
  rw [show t⁻¹ * sl.prod * t * ((m * sl.prod * t)⁻¹ * (k * t)) = (m * t)⁻¹ * k * t by group] at this
  exact ⟨m * t, mul_mem ⟨hm.1.1, hm.2⟩ d.tt.1, mem_singleton.2 (QuotientGroup.eq.2 (by rw [mul_one]; exact inv_mem this)), 1,
    one_mem _, by rw [mul_one]; exact this.1⟩
end w581521.w608183.w157254
