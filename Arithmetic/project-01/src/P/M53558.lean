import Mathlib
set_option autoImplicit false

namespace w249175.P.w830823
open Module
theorem w240283 (M : Type) [AddCommGroup M] [Module.Finite ℤ M] {r : ℕ} (h : Module.rank ℤ M ≤ r) (n : ℕ) :
    ∃ r' ≤ r, ∃ f : M → Fin r' → ZMod n, ∀ a b, f a = f b → ∃ c, IsOfFinAddOrder (a - b - (n : ℤ) • c) := by
  have e := (finBasis ℤ (M ⧸ Submodule.torsion ℤ M)).equivFun
  refine ⟨_, finrank_le_of_rank_le ((rank_quotient_le (Submodule.torsion ℤ M)).trans h), fun a i => e ((Submodule.torsion ℤ M).mkQ a) i, fun a b q => ?_⟩
  choose d hd using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun q i).symm
  obtain ⟨c, hc⟩ := (Submodule.torsion ℤ M).mkQ_surjective (e.symm d)
  have z : (Submodule.torsion ℤ M).mkQ (a - b - (n : ℤ) • c) = 0 := e.injective (funext fun i => by
    rw [map_sub, map_sub, map_smul, hc, map_sub, map_sub, map_smul, e.apply_symm_apply, map_zero]
    exact sub_eq_zero.2 (hd i))
  obtain ⟨m, hm⟩ := (Submodule.mem_torsion_iff _).1 ((Submodule.Quotient.mk_eq_zero _).1 z)
  exact ⟨c, isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨m, nonZeroDivisors.ne_zero m.2, hm⟩⟩

variable {T : Type} [AddCommGroup T]
theorem v500975 {Γ : AddSubgroup T} {r : ℕ} (h : Module.rank ℤ Γ ≤ r) (n : ℕ) {s : Finset T} (hs : ↑s ⊆ (Γ : Set T)) :
    ∃ r' ≤ r, ∃ g : T → Fin r' → ZMod n, ∀ a ∈ s, ∀ b ∈ s, g a = g b → ∃ c, IsOfFinAddOrder (a - b - (n : ℤ) • c) := by
  classical
  have le := (AddSubgroup.closure_le Γ).2 hs
  have : Module.Finite ℤ (AddSubgroup.closure (s : Set T)) := Module.Finite.iff_addGroup_fg.2 inferInstance
  obtain ⟨r', l, f, hf⟩ := w240283 (AddSubgroup.closure (s : Set T))
    ((LinearMap.rank_le_of_injective (AddSubgroup.inclusion le).toIntLinearMap (AddSubgroup.inclusion_injective le)).trans h) n
  refine ⟨r', l, fun a => if m : a ∈ s then f ⟨a, AddSubgroup.subset_closure m⟩ else 0, fun a ha b hb q => ?_⟩
  simp only [dite_eq_left ha, dite_eq_left hb] at q
  obtain ⟨c, hc⟩ := hf _ _ q
  exact ⟨c, (AddSubgroup.closure (s : Set T)).subtype.isOfFinAddOrder hc⟩

omit [AddCommGroup T] in
theorem fin {S : Set T} {K : ℕ} (h : ∀ s : Finset T, ↑s ⊆ S → s.card ≤ K) : S.encard ≤ K := by
  by_contra n
  obtain ⟨t, ht, e⟩ := Set.exists_subset_encard_eq (k := (K + 1 : ℕ)) (Order.add_one_le_of_lt (not_le.1 n))
  lift t to Finset T using Set.finite_of_encard_eq_coe e
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at e
  have := h t ht
  omega

variable {q : T → ℝ} {B : ℕ} (h0 : ∀ a, 0 ≤ q a) (hz : ∀ (n : ℤ) a, q (n • a) = n ^ 2 * q a) (hB : {a | B * q a ≤ 1}.encard ≤ B)
include h0 hz hB
theorem low (a : T) (n : ¬ IsOfFinAddOrder a) : 1 ≤ B ^ 3 * q a := by
  by_contra l
  have e := (Set.encard_le_encard_of_injOn (s := (Finset.range (B + 1) : Set ℕ)) (f := fun k : ℕ => k • a) (fun k m => ?_)
    (injective_nsmul_iff_not_isOfFinAddOrder.2 n).injOn).trans hB
  · rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range, Nat.cast_le] at e
    omega
  have w044747 : (k : ℝ) ≤ B := Nat.cast_le.2 (Nat.le_of_lt_succ (Finset.mem_range.1 m))
  show B * q (k • a) ≤ 1
  rw [← natCast_zsmul, hz, Int.cast_natCast]
  calc B * ((k : ℝ) ^ 2 * q a) ≤ B * (B ^ 2 * q a) := by have := h0 a; gcongr
    _ = B ^ 3 * q a := by ring
    _ ≤ 1 := (not_le.1 l).le

theorem w361913 (hp : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b) (ht : ∀ a b, IsOfFinAddOrder b → q (a + b) = q a) (r t : ℕ) (Γ : AddSubgroup T)
    (h : Module.rank ℤ Γ ≤ r) : {a ∈ Γ | q a ≤ t}.encard ≤ (B * ((4 * B ^ 3 * t).sqrt + 1) ^ r : ℕ) := fin fun s hs => by
  classical
  have sq : ((4 * B ^ 3 * t : ℕ) : ℝ) < ((((4 * B ^ 3 * t).sqrt + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_lt.2 (Nat.lt_succ_sqrt' _)
  generalize (4 * B ^ 3 * t).sqrt = n at sq ⊢
  obtain ⟨r', l, g, hg⟩ := v500975 h (n + 1) (s := s) fun a m => (hs m).1
  refine (Finset.card_le_mul_card_image_of_maps_to (f := g) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) B fun y _ => ?_).trans (Nat.mul_le_mul_left _ ?_)
  · rcases (s.filter (g · = y)).eq_empty_or_nonempty with e | ⟨b, hb⟩
    · rw [e]
      exact Nat.zero_le _
    have e := (Set.encard_le_encard_of_injOn (s := (s.filter (g · = y) : Set T)) (f := (· - b)) (fun a ha => ?_) sub_left_injective.injOn).trans hB
    · rwa [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at e
    obtain ⟨w845128, w986238⟩ := Finset.mem_filter.1 ha
    obtain ⟨w841755, w779527⟩ := Finset.mem_filter.1 hb
    obtain ⟨c, hc⟩ := hg a w845128 b w841755 (w986238.trans w779527.symm)
    have e := ht (((n + 1 : ℕ) : ℤ) • c) _ hc
    rw [add_sub_cancel, hz, Int.cast_natCast] at e
    have c0 : IsOfFinAddOrder c := by_contra fun z => by
      have u : q (a - b) ≤ 4 * t := by linarith [hp a b, h0 (a + b), (hs w845128).2, (hs w841755).2]
      have v := mul_le_mul_of_nonneg_left (low h0 hz hB c z) (sq_nonneg ((n + 1 : ℕ) : ℝ))
      have w := mul_le_mul_of_nonneg_left u (pow_nonneg (Nat.cast_nonneg (α := ℝ) B) 3)
      rw [e] at w
      push_cast at sq v w
      linarith
    have z := (ht 0 c c0).trans (show q 0 = 0 by simpa using hz 0 0)
    rw [zero_add] at z
    show B * q (a - b) ≤ 1
    rw [e, z, mul_zero, mul_zero]
    exact zero_le_one
  · rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact Nat.pow_le_pow_right n.succ_pos l
end w249175.P.w830823
