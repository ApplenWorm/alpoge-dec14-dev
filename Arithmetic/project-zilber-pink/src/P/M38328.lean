import P.M50748
import P.M00649

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.Top.w959494
open Polynomial Finset IntermediateField Module
theorem w004534 (s : Finset w559729) (n : ℕ) (cm : ∀ E ∈ s, Lie.w296332 E) {r : ℕ} (w797567 : n * n + n * s.sup (fun E => finrank ℚ E) + 4 ≤ r) (p : r.Prime) :
    ∃ E, E = adjoin ℚ ((v195999 (n * n) (r ^ (n * n + 1)) ∪ (X ^ (4 * r) - C 1 : ℚ[X]).rootSet ℂ) ∪ ⋃ E : s, (E.1 : Set ℂ)) ∧ 3 < r ∧ Lie.w296332 E ∧
      w565168 r n E ∧ ∀ E' ∈ s, E' ≤ E ∧ n * finrank ℚ E' ≤ finrank ℚ E := by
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
  refine ⟨adjoin ℚ S, rfl, by omega, ⟨fd, ⟨Complex.I, u _ (by rw [pow_mul, Complex.I_pow_four, one_pow]), by simp⟩,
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
namespace w581521.w243304.w474512
open Matrix Module w581521.L w581521.w234091 w581521.w234091.w763171 w581521.Top.w782741 Submodule
open w933418 (w014786 w524132)
set_option maxSynthPendingDepth 3 in
theorem w637895 (w924829 : F.w311857) (w485162 : F.w814132) (sp : w234091.w792789) {D : w063846} {c 𝔱 U} (b : w524132 D c 𝔱) (r : w014786 c 𝔱 U) {D₁ : w063846} {φ : w892880 D.n D₁.n ℤ}
    (inj : Function.Injective φ.mulVec) (hom : ∀ x, φ * ad D₁.L ℤ x = ad D.L ℤ (φ *ᵥ x) * φ) (la : ∀ x, w684624 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁)
    (z : ad D.L ℝ (c - φ.map Int.cast *ᵥ D₁.y₀) * φ.map (Int.cast : ℤ → ℝ) = 0) :
    w426908 c 𝔱 U D₁ (𝔱.comap (φ.map Int.cast).mulVecLin) φ (c - φ.map Int.cast *ᵥ D₁.y₀) := by
  have t := r.1
  have w116464 := ((w485162 D U c).2 t).2.1
  have iq := LinearMap.ker_eq_bot.1 (w544209 inj)
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have hr := w075682 hom ℝ
  have hq := w075682 hom ℚ
  have w094317 := w352397 la
  have w337609 := w891840 φ
  rw [← w337609] at z hr
  suffices k : ∀ α : Matrix _ _ ℚ, α = φ.map Int.cast → v169275.One D₁ (𝔱.comap α.mulVecLin) ∧ Top.w925012 D₁ D α (c - w343542 α *ᵥ D₁.y₀) ∧
      D.v460018 U c = (w343542 α *ᵥ · + (c - w343542 α *ᵥ D₁.y₀)) '' D₁.X ∧ (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 from
    let ⟨w456038, w475049, w303567, w824431⟩ := k _ rfl
    ⟨⟨w456038, b, r⟩, ⟨w337609 ▸ w475049, inj, la⟩, ⟨(add_sub_cancel _ _).symm, w337609 ▸ w303567⟩, w824431⟩
  intro α eα
  simp only [← eα] at iq hq hr w094317 z
  clear eα w337609 la hom inj φ
  have w059037 : ∀ x x', α *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by rw [mulVec_mulVec, hq, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ c *ᵥ w343542 α *ᵥ v = w343542 α *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [w550753, Matrix.sub_mul, sub_eq_zero, ← hr] at z
    rw [mulVec_mulVec, z, mulVec_mulVec]
  have w484899 : ∀ x, x ∈ w398963 U ↔ ∃ z, w343542 α *ᵥ z = x := fun x => by
    rw [w094317, w211200]; exact exists_congr fun z => and_iff_right w889875
  have w072722 : w287700 D₁ D ⊤ α D₁.y₀ c := by
    refine ⟨⟨w013440 x0, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => w059037 x x', by rw [← w506176, e]⟩⟩
    refine (map_injective_of_injective iq ((w094317.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, w059037 x x'⟩
    · obtain ⟨v, rfl⟩ := (w484899 w).1 c.1
      rw [← neg_mem_iff, ← w769347 t.1.1 c.2, e, e, w211200]
      exact ⟨_, b ⟨w889875, _, rfl⟩, rfl⟩
  have w130284 : D.w481399 𝔱 = 𝔱 := Submodule.ext fun a => w860166.trans
    ((forall₂_congr fun x _ => by rw [w605519, neg_eq_zero]).trans (b.2.1 a).symm)
  have w410407 : ∀ y ∈ w398963 𝔱, ∀ a ∈ w398963 U, y - a ∈ w398963 (D.w481399 U) → a ∈ w398963 𝔱 := fun y p a q o => w130284 ▸ w796401.2 fun s w => by
    have n := w359305 (L := D.L) (W := w398963 U) (fun x a x' b => w663332 (r.2.1 x a x' b)) s w
    refine w304827 sp t.1 w116464 (n a q) (w796401.2 fun u m => ?_)
    have := v511422 (L := D.L) s u (y - a)
    rwa [w796401.1 o u m, w796401.1 o _ (n u m), mulVec_zero, zero_add, mulVec_sub, w796401.1 (w130284.symm ▸ p) s w, zero_sub,
      mulVec_neg, zero_eq_neg] at this
  have w223984 := w410407 c b.1.2.2 _ ((w484899 _).2 ⟨_, rfl⟩) (w796401.2 fun u m => by
    obtain ⟨v, rfl⟩ := (w484899 u).1 m
    rw [w605519, mulVec_mulVec, z, zero_mulVec, neg_zero])
  have tor : (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 := by rw [map_comap_eq, w094317, Submodule.map_top]
  have fr := fun V : w508236 D₁.n => (equivMapOfInjective _ iq V).finrank_eq
  have r1 : w014786 D₁.y₀ (𝔱.comap α.mulVecLin) ⊤ := ⟨w072722.1, fun _ _ _ _ => trivial, by rw [top_inf_eq, fr, fr, tor, ← w094317, r.2.2.1],
    fun x _ n => (w616773 D₁ n).elim fun y q => iq ((r.2.2.2 _ (w094317.ge ⟨x, trivial, rfl⟩) (v509967 (H := ad D.L ℚ (α *ᵥ y)) (by
      rw [mulVecLin_apply, ← w343292, ← w059037, q]))).trans (map_zero _).symm)⟩
  have mem : ∀ x ∈ D₁.X, w343542 α *ᵥ x + (c - w343542 α *ᵥ D₁.y₀) ∈ D.X := fun x p =>
    (congrArg (· ∈ D.X) (by rw [mulVec_sub]; abel)).mp (w966180 _ _ _ _ _ _ w072722 x ⟨p, w889875⟩)
  refine ⟨⟨⟨⟨x0, fun x p x' q => show α *ᵥ _ ∈ 𝔱 from w059037 x x' ▸ b.1.2.1 _ p _ q, w034229.2 w223984⟩, fun a => ⟨fun p x q =>
    iq ((w059037 a x).trans (((b.2.1 _).1 p _ q).trans (map_zero _).symm)), fun p => (b.2.1 _).2 fun s w => ?_⟩,
      fun w _ => mem_iSup_of_mem ⊤ (mem_iSup_of_mem r1 w889875)⟩, r1⟩, ⟨hq, ⟨z, Top.U.w791781.2 fun φ ψ =>
        have := w990276.1 (sub_mem b.1.2.2 w223984); (b.2.1 _).1 (this φ) _ (this ψ)⟩, mem, fun x p y _ => ?_⟩,
    Set.Subset.antisymm (fun x p => ?_) (Set.image_subset_iff.2 fun x p => ⟨mem x p, (w484899 _).2 ⟨x - D₁.y₀, funext fun i => by
      simp only [mulVec_sub, Pi.sub_apply, Pi.add_apply]; ring⟩⟩), tor⟩
  · obtain ⟨u, u1, w780697⟩ := w582146 U (fun w => v286093.w458269 t.1) s
    have o : s - u ∈ D.w481399 U := w860166.2 fun x m => v286093.w458269 t.1 (by
      rw [mulVec_sub, w605519]; exact sub_mem (neg_mem (r.2.1 s w x m)) (t.1.2.1 x m u u1)) fun y q => by
        rw [w519622, w780697 _ (t.1.2.1 x m y q), neg_zero]
    obtain ⟨v, v1, rfl⟩ := tor.ge ⟨u1, w619814.1 (w410407 _ (w663332 w) _ (w663332 u1)
      ((congrArg (· ∈ w398963 (D.w481399 U)) (funext fun _ => Rat.cast_sub _ _)).mp (w663332 o)))⟩
    have := w860166.1 o _ (w094317.ge ⟨a, trivial, rfl⟩)
    rwa [mulVec_sub, mulVecLin_apply, mulVecLin_apply, ← w059037, p v v1, mulVec_zero, sub_zero] at this
  · rw [iq (p.trans (map_zero _).symm), show w729349 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  · obtain ⟨Y, a, rfl⟩ := (w564908 D U c t.1 x).1 p
    obtain ⟨Y, rfl⟩ := (w484899 Y).1 a
    refine ⟨_, w421469 Y x0, ?_⟩
    have := w477719 (V := ⊤) (A := ad D₁.L ℝ Y) (y := D₁.y₀) (α := w343542 α) (A' := ad D.L ℝ (w343542 α *ᵥ Y)) (y' := c) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by rw [w605519, w605519 (w343542 α *ᵥ Y), mulVec_neg, e])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    exact (funext fun i => by simp only [Pi.sub_apply, Pi.add_apply]; ring).trans this
end w581521.w243304.w474512
