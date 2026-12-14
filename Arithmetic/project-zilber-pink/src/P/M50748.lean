import P.M03054

set_option autoImplicit false
noncomputable section
namespace w581521.Top.w959494
open Polynomial Finset IntermediateField Module

variable {m r : ℕ} {c : Fin (m + 1) → ℕ} {ν : AbsoluteValue ℂ ℝ} {x a : ℂ}
def G (c : Fin (m + 1) → ℕ) : ℚ[X] := ∑ i, C (c i : ℚ) * ∏ j ∈ univ.erase i, (X - C ((j : ℕ) : ℚ))
theorem w098241 (x : ℂ) : aeval x (G c) = ∑ i, (c i : ℂ) * ∏ j ∈ univ.erase i, (x - (j : ℕ)) := by
  simp only [G, map_sum, map_mul, map_prod, map_sub, aeval_X, map_natCast]
theorem w676439 : (G c).natDegree ≤ m := natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans
  ((natDegree_prod_le _ _).trans (by simp only [natDegree_X_sub_C]; simp))
theorem w775830 (h : x ∈ (G c).rootSet ℂ) : star x = x := Complex.conj_eq_iff_im.2 (by_contra fun ne => by
  obtain ⟨w586492, e⟩ := mem_rootSet.1 h
  have z : ∀ j : ℕ, x - j ≠ 0 := fun j k => ne (by rw [sub_eq_zero.1 k, Complex.natCast_im])
  have s : (∑ i, (c i : ℂ) * (x - (i : ℕ))⁻¹) * ∏ j : Fin (m + 1), (x - (j : ℕ)) = 0 := by
    rw [← e, w098241, sum_mul]
    exact sum_congr rfl fun i _ => by rw [← mul_prod_erase _ _ (mem_univ i), mul_assoc, inv_mul_cancel_left₀ (z i)]
  have t := congrArg Complex.im ((mul_eq_zero.1 s).resolve_right (prod_ne_zero_iff.2 fun j _ => z j))
  have u : (∑ i, (c i : ℝ) / Complex.normSq (x - (i : ℕ))) * -x.im = 0 := by
    rw [sum_mul]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) ((Complex.im_sum _ _).symm.trans t)
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.inv_im, Complex.sub_im]
    ring
  have v := (sum_eq_zero_iff_of_nonneg fun i _ => div_nonneg (c i).cast_nonneg (Complex.normSq_nonneg _)).1
    ((mul_eq_zero.1 u).resolve_right (neg_ne_zero.2 ne))
  refine w586492 (sum_eq_zero fun i k => ?_)
  rw [Nat.cast_eq_zero.1 ((div_eq_zero_iff.1 (v i k)).resolve_right (Complex.normSq_pos.2 (z i)).ne'), Nat.cast_zero, C_0,
    zero_mul])
def v195999 (m R : ℕ) : Set ℂ := ⋃ c : Fin (m + 1) → Fin R, (G fun i => c i).rootSet ℂ

theorem v957260 {f : ℤ[X]} (w097175 : f.Monic) (h : aeval a f = 0) : FiniteDimensional ℚ ℚ⟮a⟯ ∧ finrank ℚ ℚ⟮a⟯ ≤ f.natDegree := by
  have e : aeval a (f.map (algebraMap ℤ ℚ)) = 0 := (aeval_map_algebraMap ℚ a f).trans h
  have i : IsIntegral ℚ a := ⟨_, w097175.map _, e⟩
  exact ⟨adjoin.finiteDimensional i, (adjoin.finrank i).trans_le
    ((natDegree_le_natDegree (minpoly.min ℚ a (w097175.map _) e)).trans natDegree_map_le)⟩

section
variable (w173738 : IsNonarchimedean ν) (p : r.Prime) (h : ν r < 1) (w093127 : m < r)
include w173738 p h w093127
theorem w346028 {K : w559729} [FiniteDimensional ℚ K] (d : finrank ℚ K ≤ m) (hx : x ∈ K) (x1 : ν x ≤ 1) :
    ∃ b ∈ v195999 m (r ^ (m + 1)), ν (x - b) < ν r := by
  have ρ : 0 < ν r := ν.pos (Nat.cast_ne_zero.2 p.ne_zero)
  obtain ⟨g, e, i₁, g1⟩ := Fintype.not_linearIndependent_iff.1 (show ¬ LinearIndependent ℤ fun i : Fin (m + 1) =>
      ∏ j ∈ univ.erase i, ((⟨x, hx⟩ : K) - (j : ℕ)) from fun l => by
    have := ((LinearIndependent.iff_fractionRing ℤ ℚ).1 l).fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega)
  replace e := congrArg (algebraMap K ℂ) e
  simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast, map_prod, map_sub, map_natCast, map_zero] at e
  change ∑ i, (g i : ℂ) * ∏ j ∈ univ.erase i, (x - (j : ℕ)) = 0 at e
  obtain ⟨g', hg, gc⟩ := extract_gcd g univ_nonempty
  have γ : ((univ.gcd g : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 fun z => g1 (by rw [hg _ (mem_univ _), z, zero_mul])
  have e' : ∑ i, (g' i : ℂ) * ∏ j ∈ univ.erase i, (x - (j : ℕ)) = 0 := mul_left_cancel₀ γ (by
    rw [mul_zero, mul_sum, ← e]
    exact sum_congr rfl fun i k => by rw [← mul_assoc, ← Int.cast_mul, ← hg i k])
  obtain ⟨i, hi⟩ : ∃ i, ¬ (r : ℤ) ∣ g' i := not_forall.1 fun k =>
    (Nat.prime_iff_prime_int.1 p).not_dvd_one (gc ▸ dvd_gcd fun i _ => k i)
  have R : (0 : ℤ) < (r ^ (m + 1) : ℕ) := Int.natCast_pos.2 (pow_pos p.pos _)
  have k : ∀ j, ∃ (s : Fin (r ^ (m + 1))) (q : ℤ), ((s : ℕ) : ℤ) = g' j - r ^ (m + 1) * q := fun j =>
    ⟨⟨(g' j % (r ^ (m + 1) : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ R.ne')).2 (Int.emod_lt_of_pos _ R)⟩, _,
      (Int.toNat_of_nonneg (Int.emod_nonneg _ R.ne')).trans ((Int.emod_def _ _).trans (by rw [Nat.cast_pow]))⟩
  choose s q hs using k
  have v1 : ν (aeval x (G fun j => s j)) ≤ ν r ^ (m + 1) := by
    rw [w098241, ← ν.map_neg, ← zero_sub, ← e', ← sum_sub_distrib]
    refine sum_induction _ (fun y => ν y ≤ _) (fun _ _ a b => (w173738 _ _).trans (max_le a b)) (ν.map_zero.trans_le (by positivity))
      fun j _ => ?_
    rw [← sub_mul, ← Int.cast_natCast (s j : ℕ), hs, ← Int.cast_sub, sub_sub_cancel, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      mul_assoc, map_mul, map_pow, map_mul, map_prod]
    exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (w033074 w173738 _) (by positivity)
      (prod_le_one₀ (fun _ _ => ν.nonneg _) fun l _ => v568535 w173738 x1 (w494963 w173738 l)))
  have v2 : ν (aeval ((i : ℕ) : ℂ) (G fun j => s j)) = 1 := by
    rw [w098241, sum_eq_single i (fun j _ ne => by rw [prod_eq_zero (mem_erase.2 ⟨ne.symm, mem_univ _⟩) (sub_self _), mul_zero])
      (fun z => (z (mem_univ _)).elim), map_mul, map_prod, ← Int.cast_natCast (s i : ℕ), v791575 w173738 p h fun z => hi (by
        rw [hs] at z
        exact (dvd_sub_left ((dvd_pow_self _ m.succ_ne_zero).mul_right _)).1 z), one_mul]
    refine prod_eq_one fun j hj => ?_
    rw [show ((i : ℕ) : ℂ) - (j : ℕ) = (((i : ℕ) - (j : ℕ) : ℤ) : ℂ) by push_cast; rfl]
    exact v791575 w173738 p h fun z => (mem_erase.1 hj).1 (Fin.ext (by
      have := Int.eq_zero_of_abs_lt_dvd z (abs_lt.2 (by omega)); omega))
  by_contra! w278090
  have pr : ∀ M : Multiset ℂ, (∀ b ∈ M, ν r ≤ ν (x - b)) →
      ν r ^ M.card * ν (M.map (((i : ℕ) : ℂ) - ·)).prod ≤ ν (M.map (x - ·)).prod := fun M => by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons b M ih =>
      intro k
      have w456038 := k b (Multiset.mem_cons_self _ _)
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, map_mul, pow_succ']
      rw [mul_mul_mul_comm, ← sub_add_sub_cancel _ x b]
      refine mul_le_mul ((mul_le_mul_of_nonneg_left (w173738 _ _) ρ.le).trans ?_) (ih fun y hy => k y (Multiset.mem_cons_of_mem hy))
        (by positivity) (ν.nonneg _)
      rw [mul_max_of_nonneg _ _ ρ.le]
      exact max_le ((mul_le_of_le_one_right ρ.le (v568535 w173738 (w494963 w173738 i) x1)).trans w456038) (mul_le_of_le_one_left (ν.nonneg _) h.le)
  have sp := (IsAlgClosed.splits ((G fun j => s j).map (algebraMap ℚ ℂ))).eval_eq_prod_roots
  have := mul_le_mul_of_nonneg_left (pr ((G fun j => s j).map (algebraMap ℚ ℂ)).roots fun b hb =>
    w278090 b (Set.mem_iUnion.2 ⟨s, mem_rootSet'.2 (mem_aroots'.1 hb)⟩)) (ν.nonneg ((G fun j => s j).map (algebraMap ℚ ℂ)).leadingCoeff)
  rw [mul_left_comm, ← map_mul, ← map_mul, ← sp, ← sp, eval_map_algebraMap, eval_map_algebraMap, v2, mul_one] at this
  exact (this.trans v1).not_gt (pow_lt_pow_right_of_lt_one₀ ρ h
    (Nat.lt_succ_of_le ((card_roots' _).trans (natDegree_map_le.trans w676439))))
theorem w305471 {K : w559729} [FiniteDimensional ℚ K] (d : finrank ℚ K ≤ m) (hx : x ∈ K) (x0 : x ≠ 0) :
    ∃ b ∈ adjoin ℚ (v195999 m (r ^ (m + 1))), ν (x - b) < ν x := by
  have w575353 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.ne_zero
  have ρ := ν.pos w575353
  obtain ⟨k, w456038, w475049⟩ := exists_mem_Ioc_zpow (ν.pos x0) ((one_lt_inv₀ ρ).2 h)
  have z := zpow_pos ρ (k + 1)
  rw [inv_zpow] at w456038 w475049
  obtain ⟨b, hb, l⟩ := w346028 w173738 p h w093127 d (mul_mem hx (zpow_mem (K.natCast_mem r) (k + 1))) (by
    rw [map_mul, map_zpow₀]; exact (mul_le_mul_of_nonneg_right w475049 z.le).trans_eq (inv_mul_cancel₀ z.ne'))
  refine ⟨b / r ^ (k + 1), div_mem (subset_adjoin _ _ hb) (zpow_mem (IntermediateField.natCast_mem _ r) _), lt_of_mul_lt_mul_right ?_ z.le⟩
  refine lt_trans ?_ (mul_lt_mul_of_pos_right w456038 z)
  rwa [← map_zpow₀ ν _ (k + 1), ← map_mul, sub_mul, div_mul_cancel₀ _ (zpow_ne_zero _ w575353), map_zpow₀, zpow_add_one₀ ρ.ne',
    inv_mul_cancel_left₀ (zpow_ne_zero _ ρ.ne')]
theorem v506644 {f : ℤ[X]} (w097175 : f.Monic) (d : f.natDegree * f.natDegree ≤ m) (ha : aeval a f = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ b ∈ adjoin ℚ (v195999 m (r ^ (m + 1))), ν (a - b) < ε := by
  have w962180 := @w305471 m r ν
  generalize adjoin ℚ (v195999 m (r ^ (m + 1))) = F at w962180 ⊢
  let N := adjoin F ((f.map (algebraMap ℤ F)).rootSet ℂ)
  have : (f.map (algebraMap ℤ F)).IsSplittingField F N := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have := IsSplittingField.finiteDimensional N (f.map (algebraMap ℤ F))
  have := Normal.of_isSplittingField (E := N) (f.map (algebraMap ℤ F))
  have : IsGalois F N := {}
  let ι := algebraMap N ℂ
  obtain ⟨a, rfl⟩ : ∃ a' : N, ι a' = a :=
    ⟨⟨a, subset_adjoin _ _ (mem_rootSet.2 ⟨(w097175.map _).ne_zero, (aeval_map_algebraMap F a f).trans ha⟩)⟩, rfl⟩
  have h' : v879687 ν ι r < 1 := (congrArg ν (map_natCast ι r)).trans_lt h
  have ha' : aeval a f = 0 := (map_eq_zero ι).1 ((aeval_algHom_apply ι.toIntAlgHom a f).symm.trans ha)
  obtain ⟨b, hb⟩ := v989340 (F := F) (a := a) (w588229 w173738 ι) p.ne_zero h' (fun σ iso => sub_eq_zero.1 (by_contra fun ne => by
    obtain ⟨_, d1⟩ := v957260 w097175 ha
    obtain ⟨_, d2⟩ := v957260 (a := ι (σ a)) w097175
      ((aeval_algHom_apply (ι.comp (σ : N →+* N)).toIntAlgHom a f).trans (by rw [ha', map_zero]))
    obtain ⟨b, hb, l⟩ := w962180 w173738 p h w093127 (K := ℚ⟮ι (σ a)⟯ ⊔ ℚ⟮ι a⟯) ((finrank_sup_le _ _).trans ((Nat.mul_le_mul d2 d1).trans d))
      (sub_mem (le_sup_left (a := ℚ⟮ι (σ a)⟯) (mem_adjoin_simple_self _ _))
        (le_sup_right (b := ℚ⟮ι a⟯) (mem_adjoin_simple_self _ _))) (map_sub ι _ _ ▸ (map_ne_zero ι).2 ne)
    exact l.not_ge (w050328 (w588229 w173738 ι) p h' (σ : N →+* N) iso w097175 ((Nat.le_mul_self _).trans_lt (d.trans_lt w093127)) ha'
      (σ.commutes ⟨b, hb⟩)))) e
  exact ⟨b, b.2, hb⟩
end

def v568754 (S : Set ℂ) : Prop := ∀ σ : ℂ ≃+* ℂ, ∀ a ∈ S, σ a ∈ S ∧ σ (star a) = star (σ a)
theorem v568754.v179057 {S : Set ℂ} (h : v568754 S) : v568754 (adjoin ℚ S) := fun σ a ha => by
  induction ha using adjoin_induction with
  | mem x hx => exact ⟨subset_adjoin _ _ (h σ x hx).1, (h σ x hx).2⟩
  | algebraMap q => simp
  | add x y _ _ u v => exact ⟨map_add σ x y ▸ add_mem u.1 v.1, by rw [star_add, map_add, map_add, star_add, u.2, v.2]⟩
  | inv x _ u => exact ⟨map_inv₀ σ x ▸ inv_mem u.1, by rw [star_inv₀, map_inv₀, map_inv₀, star_inv₀, u.2]⟩
  | mul x y _ _ u v => exact ⟨map_mul σ x y ▸ mul_mem u.1 v.1, by rw [star_mul', map_mul, map_mul, star_mul', u.2, v.2]⟩
theorem v029958 {S : Set ℂ} (h : ∀ a ∈ S, star a = a) : ∀ a ∈ adjoin ℚ S, star a = a := fun a ha => by
  induction ha using adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap q => simp
  | add x y _ _ u v => rw [star_add, u, v]
  | inv x _ u => rw [star_inv₀, u]
  | mul x y _ _ u v => rw [star_mul', u, v]
theorem w367578 {g : ℚ[X]} (σ : ℂ ≃+* ℂ) (h : a ∈ g.rootSet ℂ) : σ a ∈ g.rootSet ℂ :=
  mem_rootSet.2 ⟨(mem_rootSet.1 h).1, (aeval_algHom_apply (σ : ℂ →+* ℂ).toRatAlgHom a g).trans (by
    rw [(mem_rootSet.1 h).2, map_zero])⟩

theorem w641148 : w710439 := fun s n cm => by
  obtain ⟨r, w797567, p⟩ := Nat.exists_infinite_primes (n * n + n * s.sup (fun E => finrank ℚ E) + 4)
  have w773159 : 0 < 4 * r := by omega
  let g : ℚ[X] := X ^ (4 * r) - C 1
  have w894435 : ∀ z : ℂ, z ∈ g.rootSet ℂ ↔ z ^ (4 * r) = 1 := fun z => by
    rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero w773159 1)]; simp [sub_eq_zero]
  have re : ∀ a ∈ v195999 (n * n) (r ^ (n * n + 1)), star a = a := fun a h => w775830 (Set.mem_iUnion.1 h).choose_spec
  let S := (v195999 (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) ∪ ⋃ E : s, (E.1 : Set ℂ)
  have fd : FiniteDimensional ℚ (adjoin ℚ S) := by
    have : Finite ↥(v195999 (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) :=
      (Set.finite_iUnion fun _ => rootSet_finite _ _).union (rootSet_finite _ _)
    have := finiteDimensional_adjoin (K := ℚ) (S := v195999 (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) fun a h =>
      IsAlgebraic.isIntegral (h.elim (fun h => ⟨_, mem_rootSet.1 (Set.mem_iUnion.1 h).choose_spec⟩) fun h => ⟨_, mem_rootSet.1 h⟩)
    have := fun E : s => (cm E.1 E.2).1
    rw [adjoin_union, adjoin_iUnion, iSup_congr fun E : s => adjoin_self ℚ E.1]
    infer_instance
  have u : ∀ z : ℂ, z ^ (4 * r) = 1 → z ∈ adjoin ℚ S := fun z h => subset_adjoin _ _ (.inl (.inr ((w894435 z).2 h)))
  refine ⟨r, adjoin ℚ S, p, by omega, ⟨fd, ⟨Complex.I, u _ (by rw [pow_mul, Complex.I_pow_four, one_pow]), by simp⟩,
    v568754.v179057 ?_⟩, fun ν w173738 h f w097175 d a ha ε e => ?_, fun E hE => ⟨fun a h => subset_adjoin _ _ (.inr (Set.mem_iUnion.2 ⟨⟨E, hE⟩, h⟩)), ?_⟩⟩
  · rintro σ a ((h | h) | h)
    · have k : σ a ∈ v195999 _ _ := Set.mem_iUnion.2 ⟨_, w367578 σ (Set.mem_iUnion.1 h).choose_spec⟩
      exact ⟨.inl (.inl k), by rw [re _ h, re _ k]⟩
    · have k : ∀ z ∈ g.rootSet ℂ, star z = z⁻¹ := fun z h =>
        (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one ((w894435 z).1 h) w773159.ne')).symm
      exact ⟨.inl (.inr (w367578 σ h)), by rw [k _ h, k _ (w367578 σ h), map_inv₀]⟩
    · obtain ⟨E, h⟩ := Set.mem_iUnion.1 h
      exact ((cm E.1 E.2).2.2 σ a h).imp_left fun k => .inr (Set.mem_iUnion.2 ⟨E, k⟩)
  · obtain ⟨b, hb, l⟩ := v506644 (m := n * n) w173738 p h (by omega) w097175 (Nat.mul_le_mul d d) ha e
    exact ⟨b, adjoin.mono ℚ _ _ (fun _ k => .inl (.inl k)) hb, v029958 re b hb, l⟩
  · have z := Complex.isPrimitiveRoot_exp r p.ne_zero
    have l := finrank_le_of_le_right (adjoin_simple_le_iff.2 (u _ (by rw [pow_mul', z.pow_eq_one, one_pow])))
    rw [adjoin.finrank (z.isIntegral p.pos).tower_top, ← cyclotomic_eq_minpoly_rat z p.pos, natDegree_cyclotomic,
      Nat.totient_prime p] at l
    have := Nat.mul_le_mul_left n (le_sup (f := fun E : w559729 => finrank ℚ E) hE)
    omega

end w581521.Top.w959494
