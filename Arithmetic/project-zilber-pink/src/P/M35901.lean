import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.v977017
open AddSubgroup Module Polynomial
variable {M M' : Type} [AddCommGroup M] [AddCommGroup M'] {H K : AddSubgroup M}

theorem w281353 (f : M →+ M') (h : H ≤ K) : H.relIndex K = (H.map f).relIndex (K.map f) * (H ⊓ f.ker).relIndex (K ⊓ f.ker) := by
  rw [relIndex_map_map, show K ⊔ f.ker = K ⊔ (H ⊔ f.ker) by rw [← sup_assoc, sup_of_le_left h], relIndex_sup_right,
    ← inf_relIndex_right (H ⊔ f.ker), sup_inf_assoc_of_le _ h, ← relIndex_mul_relIndex H (H ⊔ f.ker ⊓ K) K le_sup_left
      (sup_le h inf_le_right), relIndex_sup_left, mul_comm, ← inf_relIndex_right H, ← inf_assoc, inf_comm f.ker,
    inf_of_le_left (inf_le_left.trans h)]
theorem v498322 {Y : Type} [Finite Y] (ψ : K → Y) (h : ∀ x y, ψ x = ψ y → x.1 - y.1 ∈ H) :
    H.relIndex K ≠ 0 ∧ H.relIndex K ≤ Nat.card Y := by
  have i : Function.Injective fun q : K ⧸ H.addSubgroupOf K => ψ q.out := fun p q e =>
    Quotient.out_equiv_out.1 (QuotientAddGroup.leftRel_apply.2 (by rw [neg_add_eq_sub]; exact h _ _ e.symm))
  exact ⟨index_ne_zero_iff_finite.2 (.of_injective _ i), Nat.card_le_card_of_injective _ i⟩

variable (H) in
def v337716 (f : M →+ M) : ℕ := (H.map f).relIndex H
variable (H) in
def w219224 (f : M →+ M) : ℕ := (⊥ : AddSubgroup M).relIndex (H ⊓ f.ker)
theorem mul {f g : M →+ M} (a : H.map f ≤ H) (b : H.map g ≤ H) : v337716 H (f.comp g) * w219224 H f * w219224 H g = v337716 H f * v337716 H g * w219224 H (f.comp g) ∧
    (w219224 H f ≠ 0 → w219224 H g ≠ 0 → w219224 H (f.comp g) ≠ 0) := by
  have e1 := relIndex_mul_relIndex _ _ H (AddSubgroup.map_mono (f := f) b) a
  have e2 := w281353 f b
  have w694113 := w281353 g (bot_le (a := H ⊓ (f.comp g).ker))
  have w033666 := relIndex_mul_relIndex ⊥ _ _ bot_le (inf_le_inf_right f.ker b)
  rw [AddSubgroup.map_bot, bot_inf_eq, inf_assoc, inf_of_le_right (show g.ker ≤ (f.comp g).ker from fun x (e : g x = 0) =>
    show f (g x) = 0 by rw [e, map_zero]), show (H ⊓ (f.comp g).ker).map g = H.map g ⊓ f.ker from le_antisymm
      (by rintro _ ⟨x, p, rfl⟩; exact ⟨⟨x, p.1, rfl⟩, p.2⟩) (by rintro _ ⟨⟨x, p, rfl⟩, q⟩; exact ⟨x, ⟨p, q⟩, rfl⟩)] at w694113
  unfold v337716 w219224
  rw [← AddSubgroup.map_map, ← e1, e2, w694113, ← w033666]
  exact ⟨by ring, fun p q => mul_ne_zero (left_ne_zero_of_mul p) q⟩
theorem w857491 {f : AddMonoid.End M} (a : H.map f ≤ H) (z : w219224 H f ≠ 0) (n : ℕ) : H.map (f ^ n : AddMonoid.End M) ≤ H ∧
    w219224 H (f ^ n : AddMonoid.End M) ≠ 0 ∧ v337716 H (f ^ n : AddMonoid.End M) * w219224 H f ^ n = v337716 H f ^ n * w219224 H (f ^ n : AddMonoid.End M) := by
  induction n with
  | zero =>
    have : w219224 H (AddMonoidHom.id M) = 1 := by rw [w219224, AddMonoidHom.ker_id, inf_bot_eq, relIndex_self]
    exact ⟨(AddSubgroup.map_id H).le, this.trans_ne one_ne_zero, (congrArg (relIndex · H * 1) (AddSubgroup.map_id H)).trans
      ((congrArg (· * 1) (relIndex_self H)).trans (congrArg (1 * ·) this.symm))⟩
  | succ n ih =>
    obtain ⟨p, q⟩ := mul a ih.1
    rw [pow_succ' f]
    refine ⟨(AddSubgroup.map_map _ _ _).ge.trans ((AddSubgroup.map_mono ih.1).trans a), q z ih.2.1, mul_right_cancel₀ ih.2.1 ?_⟩
    change v337716 H (f.comp _) * _ * _ = _ * w219224 H (f.comp _) * _
    linear_combination w219224 H f ^ n * p + v337716 H f * w219224 H (f.comp (f ^ n : AddMonoid.End M)) * ih.2.2

theorem w439201 [Module.Finite ℤ M] {l : ℕ} (z : l ≠ 0) : (nsmulAddMonoidHom (α := M) l).range.index =
    l ^ finrank ℤ M * Nat.card (nsmulAddMonoidHom (α := M) l).ker ∧ Finite (nsmulAddMonoidHom (α := M) l).ker := by
  let T := Submodule.torsion ℤ M
  have : Finite T := Module.finite_of_fg_torsion T Submodule.torsion_isTorsion
  have m : ∀ x, l • x ∈ T → x ∈ T := fun x ⟨n, e⟩ => ⟨n * ⟨l, mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.2 z)⟩,
    (mul_smul _ _ _).trans ((congrArg (n • ·) (natCast_zsmul x l)).trans e)⟩
  have le : (nsmulAddMonoidHom (α := M) l).ker ≤ T.toAddSubgroup := fun x (e : l • x = 0) => m x (e ▸ zero_mem T)
  refine ⟨?_, .of_injective _ (inclusion_injective le)⟩
  have e1 := w281353 T.mkQ.toAddMonoidHom (le_top (a := (nsmulAddMonoidHom (α := M) l).range))
  have e2 := w281353 (nsmulAddMonoidHom (α := M) l) (bot_le (a := T.toAddSubgroup))
  have w694113 : T.toAddSubgroup.map (nsmulAddMonoidHom l) = (nsmulAddMonoidHom (α := M) l).range ⊓ T.toAddSubgroup := le_antisymm
    (by rintro _ ⟨x, p, rfl⟩; exact ⟨⟨x, rfl⟩, nsmul_mem p l⟩) (by rintro _ ⟨⟨x, rfl⟩, p⟩; exact ⟨x, m x p, rfl⟩)
  rw [relIndex_top_right, AddSubgroup.map_top_of_surjective _ T.mkQ_surjective, relIndex_top_right, top_inf_eq,
    show T.mkQ.toAddMonoidHom.ker = T.toAddSubgroup from congrArg Submodule.toAddSubgroup T.ker_mkQ,
    show (nsmulAddMonoidHom l).range.map T.mkQ.toAddMonoidHom = (nsmulAddMonoidHom l).range from le_antisymm
      (by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨T.mkQ x, rfl⟩) (by rintro _ ⟨⟨x⟩, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩),
    index_range_nsmul (M ⧸ T), finrank_quotient_eq_of_le_torsion le_rfl] at e1
  rw [AddSubgroup.map_bot, bot_inf_eq, inf_of_le_right le, w694113, ← relIndex_mul_relIndex ⊥ _ T.toAddSubgroup bot_le inf_le_right] at e2
  rw [e1, mul_left_cancel₀ (by
    rw [relIndex_bot_left]; exact (@Nat.card_pos _ _ (.of_injective _ (inclusion_injective inf_le_right))).ne') e2, relIndex_bot_left]
theorem v857391 [Module.Finite ℤ H] {l : ℕ} (z : l ≠ 0) :
    v337716 H (nsmulAddMonoidHom l) = l ^ finrank ℤ H * w219224 H (nsmulAddMonoidHom l) ∧ w219224 H (nsmulAddMonoidHom l) ≠ 0 := by
  obtain ⟨a, b⟩ := w439201 (M := H) z
  have e : w219224 H (nsmulAddMonoidHom l) = Nat.card (nsmulAddMonoidHom (α := H) l).ker := (relIndex_bot_left _).trans (Nat.card_congr
    ⟨fun x => ⟨⟨x, x.2.1⟩, Subtype.ext x.2.2⟩, fun x => ⟨x.1, x.1.2, congrArg Subtype.val x.2⟩, fun _ => rfl, fun _ => rfl⟩)
  rw [e, v337716, relIndex, addSubgroupOf_map_nsmulAddMonoidHom_eq_range]
  exact ⟨a, Nat.card_pos.ne'⟩
theorem w358874 [Module.Finite ℤ K] (h : H ≤ K) : Module.Finite ℤ H ∧ finrank ℤ H ≤ finrank ℤ K :=
  ⟨.of_injective (inclusion h).toIntLinearMap (inclusion_injective h),
    (inclusion h).toIntLinearMap.finrank_le_finrank_of_injective (inclusion_injective h)⟩
theorem w384863 [Module.Finite ℤ H] (f : M →+ M') : Module.Finite ℤ (H.map f) ∧ finrank ℤ (H.map f) + finrank ℤ ↥(H ⊓ f.ker) = finrank ℤ H := by
  have s := f.addSubgroupMap_surjective H
  refine ⟨.of_surjective (f.addSubgroupMap H).toIntLinearMap s, ?_⟩
  rw [← (LinearMap.ker (f.addSubgroupMap H).toIntLinearMap).finrank_quotient_add_finrank,
    (LinearMap.quotKerEquivOfSurjective _ s).finrank_eq]
  exact congrArg _ (AddEquiv.toIntLinearEquiv ⟨⟨fun x => ⟨⟨x, x.2.1⟩, Subtype.ext x.2.2⟩,
    fun x => ⟨x.1, x.1.2, congrArg Subtype.val x.2⟩, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩).finrank_eq
theorem w601100 (f : M →+ M') [Module.Finite ℤ (H.map f)] [Module.Finite ℤ ↥(H ⊓ f.ker)] : Module.Finite ℤ H :=
  Module.Finite.of_exact (f := (inclusion (inf_le_left : H ⊓ f.ker ≤ H)).toIntLinearMap) (g := (f.addSubgroupMap H).toIntLinearMap)
    (fun x => ⟨fun e => ⟨⟨x, x.2, congrArg Subtype.val e⟩, rfl⟩, fun ⟨y, e⟩ => e ▸ Subtype.ext y.2.2⟩) (f.addSubgroupMap_surjective H)
theorem w262149 [Module.Finite ℤ H] (h : H ≤ K) (z : H.relIndex K ≠ 0) : Module.Finite ℤ K ∧ finrank ℤ H = finrank ℤ K := by
  have : Finite (K.map (QuotientAddGroup.mk' H)) := Nat.finite_of_card_ne_zero (by
    rwa [← relIndex_ker, QuotientAddGroup.ker_mk'])
  have e : K ⊓ (QuotientAddGroup.mk' H).ker = H := by rw [QuotientAddGroup.ker_mk', inf_of_le_right h]
  have : Module.Finite ℤ ↥(K ⊓ (QuotientAddGroup.mk' H).ker) := by rwa [e]
  have := w601100 (H := K) (QuotientAddGroup.mk' H)
  have r := (w384863 (H := K) (QuotientAddGroup.mk' H)).2
  rw [e, finrank_eq_zero_iff_isTorsion.2 (AddMonoid.isTorsion_iff_isTorsion_int.1 is_add_torsion_of_finite), zero_add] at r
  exact ⟨this, r⟩

theorem v185148 {m : ℕ} (p : (m + 1).Prime) : ∃ a b c : ℤ[X], X ^ m = ((m + 1 : ℕ) : ℤ[X]) * a + ∑ i ∈ Finset.range (m + 1), (X + 1) ^ i ∧
    ((m + 1 : ℕ) : ℤ[X]) = X ^ m * b + c * ∑ i ∈ Finset.range (m + 1), (X + 1) ^ i := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq p (X : ℤ[X]) 1
  have k : ∑ i ∈ Finset.range (m + 1), (X + 1 : ℤ[X]) ^ i = X ^ m + ((m + 1 : ℕ) : ℤ[X]) * r := mul_right_cancel₀ X_ne_zero (by
    linear_combination geom_sum_mul (X + 1 : ℤ[X]) (m + 1) + e)
  obtain ⟨t, rfl⟩ : ∃ t, r = 1 - X * t := (X_dvd_iff.2 (show (1 - r).coeff 0 = 0 by
    have := congrArg (eval 0) k
    have z : (m + 1 : ℤ) ≠ 0 := by positivity
    simp [eval_finset_sum, (Nat.succ_lt_succ_iff.1 p.one_lt).ne', z] at this
    rw [coeff_zero_eq_eval_zero, eval_sub, this, eval_one, sub_self])).imp fun t e => by linear_combination -e
  exact ⟨X * t - 1, ((m + 1 : ℕ) : ℤ[X]) * t ^ m - ∑ i ∈ Finset.range m, (X * t) ^ i, ∑ i ∈ Finset.range m, (X * t) ^ i, by
    rw [k]; ring, by rw [k]; linear_combination ((m + 1 : ℕ) : ℤ[X]) * geom_sum_mul (X * t) m⟩

theorem v229546 {m : ℕ} (p : (m + 1).Prime) {D N : AddMonoid.End M} (n : N = ∑ i ∈ Finset.range (m + 1), (D + 1) ^ i)
    (s : N * D = 0) [Module.Finite ℤ H] (a : H.map D ≤ H) :
    (H.map N).relIndex (H ⊓ D.ker) ^ m * (m + 1) ^ finrank ℤ H =
      (H.map D).relIndex (H ⊓ N.ker) ^ m * (m + 1) ^ ((m + 1) * finrank ℤ ↥(H ⊓ D.ker)) ∧ (H.map N).relIndex (H ⊓ D.ker) ≠ 0 := by
  have st : ∀ {B : AddSubgroup M}, B.map D ≤ B → ∀ q : ℤ[X], ∀ x ∈ B, aeval D q x ∈ B := fun b q x h => by
    induction q using Polynomial.induction_on with
    | C c => rw [aeval_C, Algebra.algebraMap_eq_smul_one]; exact zsmul_mem h c
    | add _ _ u v => rw [map_add]; exact add_mem u v
    | monomial k c u => rw [pow_succ', mul_left_comm, map_mul, aeval_X]; exact b ⟨_, u, rfl⟩
  have w770535 : aeval D (∑ i ∈ Finset.range (m + 1), (X + 1 : ℤ[X]) ^ i) = N := by simp [n]
  have s' : D * N = 0 := by
    have := congrArg (aeval D) (mul_comm (X : ℤ[X]) (∑ i ∈ Finset.range (m + 1), (X + 1) ^ i))
    rwa [map_mul, map_mul, w770535, aeval_X, s] at this
  have nz : ∀ x, D x = 0 → N x = (m + 1) • x := fun x e => by
    rw [n]
    refine (AddMonoidHom.finsetSum_apply _ _ _).trans ((Finset.sum_congr rfl fun i q => ?_).trans
      ((Finset.sum_const x).trans (by rw [Finset.card_range])))
    clear q
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ]; exact (congrArg _ (show D x + x = x by rw [e, zero_add])).trans ih
  have w747348 : H.map D ≤ H ⊓ N.ker := le_inf a (by rintro _ ⟨x, -, rfl⟩; exact DFunLike.congr_fun s x)
  have w583709 : H.map N ≤ H ⊓ D.ker := by rintro _ ⟨x, h, rfl⟩; exact ⟨w770535 ▸ st a _ x h, DFunLike.congr_fun s' x⟩
  obtain ⟨f1, f2⟩ := w384863 (H := H) D
  have := (w358874 (inf_le_left : H ⊓ D.ker ≤ H)).1
  obtain ⟨r1, r2⟩ := v857391 (H := H ⊓ D.ker) p.ne_zero
  obtain ⟨w080042, w773159⟩ := v857391 (H := H.map D) p.ne_zero
  obtain ⟨u, v, w, w087246, w105579⟩ := v185148 p
  have w358612 := congrArg (aeval D) (w105579.trans (congrArg (· + _) (mul_comm _ v)))
  replace w087246 := congrArg (aeval D) w087246
  replace w105579 := congrArg (aeval D) w105579
  rw [map_add, map_mul, map_pow, aeval_X, map_natCast, w770535] at w087246
  rw [map_add, map_mul, map_mul, map_pow, aeval_X, map_natCast, w770535] at w105579 w358612
  have w253539 : ∀ x ∈ H.map D, aeval D w (N x) = 0 := fun x h => (congrArg _ (w747348 h).2).trans (map_zero _)
  have w223984 : ∀ x ∈ H.map D, (D ^ m) x = (m + 1) • aeval D u x := fun x h =>
    (DFunLike.congr_fun w087246 x).trans ((congrArg (_ + ·) (w747348 h).2).trans (add_zero _))
  have y2 : ∀ x ∈ H.map D, (m + 1) • x = (D ^ m) (aeval D v x) ∧ (m + 1) • x = aeval D v ((D ^ m) x) := fun x h =>
    ⟨(DFunLike.congr_fun w105579 x).trans ((congrArg (_ + ·) (w253539 x h)).trans (add_zero _)),
      (DFunLike.congr_fun w358612 x).trans ((congrArg (_ + ·) (w253539 x h)).trans (add_zero _))⟩
  have x1 : v337716 (H.map D) (D ^ m : AddMonoid.End M) = v337716 (H.map D) (nsmulAddMonoidHom (m + 1)) := congrArg (relIndex · _) (le_antisymm
    (by rintro _ ⟨x, h, rfl⟩; exact ⟨_, st (AddSubgroup.map_mono a) u x h, (w223984 x h).symm⟩)
    (by rintro _ ⟨x, h, rfl⟩; exact ⟨_, st (AddSubgroup.map_mono a) v x h, (y2 x h).1.symm⟩))
  have w838305 : w219224 (H.map D) (D ^ m : AddMonoid.End M) = w219224 (H.map D) (nsmulAddMonoidHom (m + 1)) := congrArg (relIndex ⊥) (le_antisymm
    (fun x h => ⟨h.1, (y2 x h.1).2.trans ((congrArg _ h.2).trans (map_zero _))⟩)
    fun x h => ⟨h.1, (w223984 x h.1).trans ((map_nsmul _ _ _).symm.trans ((congrArg _ h.2).trans (map_zero _)))⟩)
  have e0 : ((H ⊓ D.ker).map N).relIndex (H.map N) = ((H ⊓ N.ker).map D).relIndex (H.map D) := by
    have k : ∀ f g : M →+ M, ((H ⊓ f.ker).map g).relIndex (H.map g) = (H ⊓ f.ker ⊔ H ⊓ g.ker).relIndex H := fun f g => by
      rw [w281353 g (sup_le inf_le_left inf_le_left : _ ≤ H), AddSubgroup.map_sup, (AddSubgroup.map_eq_bot_iff _).2 (inf_le_right : H ⊓ g.ker ≤ _), sup_bot_eq,
        relIndex_eq_one.2 (le_inf le_sup_right inf_le_right), mul_one]
    exact (k D N).trans ((congrArg (relIndex · H) (sup_comm _ _)).trans (k N D).symm)
  have e1 := relIndex_mul_relIndex _ _ _ (AddSubgroup.map_mono (f := N) (inf_le_left : H ⊓ D.ker ≤ H)) w583709
  have e2 := relIndex_mul_relIndex _ _ _ (AddSubgroup.map_mono (f := D) w747348) (AddSubgroup.map_mono (inf_le_left : H ⊓ N.ker ≤ H))
  have w694113 := w281353 D w747348
  have w033666 := relIndex_mul_relIndex ⊥ _ _ bot_le (inf_le_inf_right D.ker w747348)
  rw [v337716, show (H ⊓ D.ker).map (nsmulAddMonoidHom (m + 1)) = (H ⊓ D.ker).map N from le_antisymm
    (by rintro _ ⟨x, h, rfl⟩; exact ⟨x, h, nz x h.2⟩) (by rintro _ ⟨x, h, rfl⟩; exact ⟨x, h, (nz x h.2).symm⟩), ← e1, e0] at r1
  rw [w219224, show H ⊓ D.ker ⊓ (nsmulAddMonoidHom (m + 1)).ker = H ⊓ N.ker ⊓ D.ker from le_antisymm
    (fun x h => ⟨⟨h.1.1, (nz x h.1.2).trans h.2⟩, h.1.2⟩) fun x h => ⟨⟨h.1.1, h.2⟩, (nz x h.2).symm.trans h.1.2⟩, ← w033666] at r1 r2
  have z := (w857491 (AddSubgroup.map_mono a) (left_ne_zero_of_mul r2) m).2.2
  rw [x1, w838305, w080042, mul_right_comm, mul_left_inj' w773159] at z
  unfold v337716 w219224 at z
  rw [← e2] at z
  have n0 := r1.trans_ne (mul_ne_zero (pow_ne_zero _ p.ne_zero) r2)
  refine ⟨mul_right_cancel₀ (pow_ne_zero m (left_ne_zero_of_mul r2)) ?_, right_ne_zero_of_mul n0⟩
  have := congrArg (· ^ m) r1
  simp only [mul_pow] at this z
  rw [w694113, ← f2, pow_add, add_mul m, one_mul, pow_add, mul_comm m, pow_mul, mul_pow]
  generalize (m + 1) ^ finrank ℤ ↥(H ⊓ D.ker) = β at this ⊢
  linear_combination (H.map N).relIndex (H ⊓ D.ker) ^ m * β * z + ((H.map D).map D).relIndex ((H ⊓ N.ker).map D) ^ m * β * this

theorem v156560 {l : ℕ} (p : l.Prime) {D N : AddMonoid.End M} (n : N = ∑ i ∈ Finset.range l, (D + 1) ^ i) (s : N * D = 0)
    {E V : AddSubgroup M} [Module.Finite ℤ E] (a : E.map D ≤ E) (b : V ≤ V.comap D) (h1 : E ⊓ N.ker ≤ E.map D)
    (h2 : ∀ x, D x ∈ V → ∃ e ∈ E ⊓ D.ker, ∃ y, x - e - N y ∈ V) (h3 : (E ⊔ V).index ≠ 0) :
    finrank ℤ ↥(E ⊓ V) ≤ l * finrank ℤ ↥(E ⊓ D.ker ⊓ V) := by
  obtain _ | m := l
  · exact absurd p Nat.not_prime_zero
  let π := QuotientAddGroup.mk' V
  let D' : AddMonoid.End (M ⧸ V) := QuotientAddGroup.map V V D b
  have w794211 : π.ker = V := QuotientAddGroup.ker_mk' V
  have c : ∀ x, (∑ i ∈ Finset.range (m + 1), (D' + 1) ^ i) (π x) = π (N x) := fun x => by
    rw [n]
    refine (AddMonoidHom.finsetSum_apply _ _ _).trans (.trans (Finset.sum_congr rfl fun i _ => ?_)
      ((map_sum π _ _).symm.trans (congrArg π (AddMonoidHom.finsetSum_apply _ _ _).symm)))
    clear * -
    induction i generalizing x with
    | zero => rfl
    | succ i ih => rw [pow_succ, pow_succ]; exact ih ((D + 1) x)
  generalize hN : ∑ i ∈ Finset.range (m + 1), (D' + 1) ^ i = N' at c
  have := (w358874 (inf_le_left : E ⊓ D.ker ≤ E)).1
  obtain ⟨f1, f2⟩ := w384863 (H := E) π
  obtain ⟨-, w207706⟩ := w384863 (H := E ⊓ D.ker) π
  obtain ⟨w816711, w337210⟩ := w262149 (le_top (a := E.map π)) (by
    rwa [← AddSubgroup.map_top_of_surjective π (QuotientAddGroup.mk'_surjective V), relIndex_map_map, top_sup_eq, relIndex_top_right, w794211])
  have := (w358874 (inf_le_left : ⊤ ⊓ D'.ker ≤ ⊤)).1
  have le : (E ⊓ D.ker).map π ≤ ⊤ ⊓ D'.ker := by rintro _ ⟨x, h, rfl⟩; exact ⟨trivial, (congrArg π h.2).trans (map_zero π)⟩
  have w182488 := (w358874 le).2
  have s' : N' * D' = 0 := AddMonoidHom.ext (by rintro ⟨x⟩; exact (c (D x)).trans (congrArg π (DFunLike.congr_fun s x)))
  obtain ⟨g1, g2⟩ := v229546 p n s a
  obtain ⟨w731638, w969539⟩ := v229546 (H := ⊤) p hN.symm s' le_top
  have k : (AddSubgroup.map N' ⊤).relIndex (⊤ ⊓ D'.ker) ≤ (E.map N).relIndex (E ⊓ D.ker) := by
    have d : (AddSubgroup.map N' ⊤).relIndex ((E ⊓ D.ker).map π ⊔ AddSubgroup.map N' ⊤) ∣ (E.map N).relIndex (E ⊓ D.ker) := by
      rw [relIndex_sup_right, ← relIndex_comap]
      exact relIndex_dvd_of_le_left _ (by rintro _ ⟨x, -, rfl⟩; exact ⟨_, trivial, c x⟩)
    refine (relIndex_le_of_le_right ?_ (ne_zero_of_dvd_ne_zero g2 d)).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero g2) d)
    rintro ⟨x⟩ h
    obtain ⟨e, u, y, v⟩ := h2 x (w794211.le h.2)
    exact AddSubgroup.mem_sup.2 ⟨_, ⟨e, u, rfl⟩, _, ⟨_, trivial, c y⟩, (QuotientAddGroup.eq_iff_sub_mem.2 (sub_sub x e _ ▸ v)).symm⟩
  rw [relIndex_eq_one.2 h1, one_pow, one_mul, ← f2, ← w207706, w794211, w337210, pow_add, ← mul_assoc] at g1
  have := (Nat.pow_le_pow_iff_right p.one_lt).1 ((pow_add _ _ _).trans_le ((Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _
    (Nat.pos_of_ne_zero (left_ne_zero_of_mul (w731638.symm.trans_ne (mul_ne_zero (pow_ne_zero _ w969539) (pow_ne_zero _ p.ne_zero)))))).trans
      (w731638.ge.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left k m))))).trans g1.le))
  nlinarith

end w581521.v977017
