import Mathlib
import P.M21020
import P.M42012
import P.M75183
import P.M12027

set_option autoImplicit false

namespace w581521.w209888
open Matrix
variable (S : w911996)

theorem w690547 {α : ℂ} (h : IsAlgebraic ℚ α) : ∃ C : ℝ, ∀ σ : ℂ ≃+* ℂ, ‖σ α‖ ≤ C := by
  have hp : minpoly ℚ α ≠ 0 := minpoly.ne_zero h.isIntegral
  obtain ⟨C, hC⟩ := ((Polynomial.rootSet_finite (minpoly ℚ α) ℂ).image (fun z : ℂ => ‖z‖)).bddAbove
  refine ⟨C, fun σ => hC ⟨σ α, ?_, rfl⟩⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨hp, ?_⟩
  have e := Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toRatAlgHom α (minpoly ℚ α)
  rw [minpoly.aeval, map_zero] at e
  exact e

theorem w529183 {z : ℂ} (h : IsAlgebraic ℚ z) : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : ℂ) * z) := by
  have h' : IsAlgebraic ℤ z := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h
  have key : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ (d • z) := by
    first
    | exact h'.exists_integral_multiple
    | exact IsAlgebraic.exists_integral_multiple h'
    | (obtain ⟨d, hd, hi⟩ := h'.exists_integral_multiple; exact ⟨d, hd, hi⟩)
    | (obtain ⟨x, d, hd, hx⟩ := w855849 h'; exact ⟨d, hd, by rw [zsmul_eq_mul, mul_comm]; exact hx ▸ x.2⟩)
  obtain ⟨d, hd, hi⟩ := key
  exact ⟨d, hd, by simpa [zsmul_eq_mul] using hi⟩

theorem w885575 (w109143 : w810138.F.w410957) (w059456 : w581521.F.w406020) (w858088 : w581521.F.w600746) (D : w063846) :
    ∃ (y : w295602 D.n ℝ) (k : IntermediateField ℚ ℂ) (η : ℝ), (S.C D).w231743 k y ∧ (S.C D).v489348 k y η := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have adm : D.w668408 ⊤ D.y₀ := ⟨hy0, fun _ _ _ _ => Submodule.mem_top, w581521.L.w889875⟩
  obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨_, (w059456 D).2.2 ⊤ D.y₀ adm⟩
  have cm : D.w296332 y := hy.2
  have alg : ∀ i j, IsAlgebraic ℚ ((S.C D).θ 3 y i / (S.C D).θ 3 y j) := fun i j =>
    mem_algebraicClosure_iff.1 (w581521.w234091.v747052.w183156 w109143 w059456 w858088 (S.C D) (by norm_num) (dvd_refl 3) cm i j)
  have w986056 : IsAlgebraic ℚ ((S.C D).ζ 3) := ((S.C D).base 3 (by norm_num) (dvd_refl 3)).2
  set T : Set ℂ := insert ((S.C D).ζ 3)
    (Set.range fun p : Fin ((S.C D).r 3) × Fin ((S.C D).r 3) => (S.C D).θ 3 y p.1 / (S.C D).θ 3 y p.2) with w416322
  have hT : ∀ x ∈ T, IsIntegral ℚ x := by
    rintro x (rfl | ⟨p, rfl⟩)
    · exact w986056.isIntegral
    · exact (alg p.1 p.2).isIntegral
  haveI : Finite T := ((Set.finite_range _).insert _).to_subtype
  have fd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) := IntermediateField.finiteDimensional_adjoin hT
  have mem : ∀ i j, (S.C D).θ 3 y i / (S.C D).θ 3 y j ∈ IntermediateField.adjoin ℚ T := fun i j =>
    IntermediateField.subset_adjoin ℚ T (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
  have w660186 : (S.C D).w231743 (IntermediateField.adjoin ℚ T) y :=
    ⟨cm.1, fd, IntermediateField.subset_adjoin ℚ T (Set.mem_insert _ _), mem⟩
  refine ⟨y, IntermediateField.adjoin ℚ T, ?_⟩
  by_cases h0 : ∀ i, (S.C D).θ 3 y i = 0
  · refine ⟨0, w660186, le_refl _, 1, one_ne_zero, fun i => ?_⟩
    simp only [h0 i, mul_zero, map_zero, norm_zero, Real.exp_zero]
    exact ⟨zero_mem _, isIntegral_zero, fun _ => zero_le_one⟩
  push_neg at h0
  obtain ⟨j, hj⟩ := h0
  choose d hd hi using fun i => w529183 (alg i j)
  set d0 : ℤ := ∏ i, d i with w579870
  have w545103 : d0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hd i
  have w060453 : ∀ i, IsIntegral ℤ ((d0 : ℂ) * ((S.C D).θ 3 y i / (S.C D).θ 3 y j)) := by
    intro i
    have e : (d0 : ℂ) = ((∏ i' ∈ Finset.univ.erase i, d i' : ℤ) : ℂ) * (d i : ℂ) := by
      rw [← Int.cast_mul, w579870, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rw [e, mul_assoc]
    exact (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := ∏ i' ∈ Finset.univ.erase i, d i')).mul (hi i)
  choose C hC using fun i => w690547 ((w060453 i).tower_top (A := ℚ)).isAlgebraic
  refine ⟨Real.log (1 + ∑ i, |C i|), w660186, Real.log_nonneg (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i)]),
    (d0 : ℂ) / (S.C D).θ 3 y j, div_ne_zero (Int.cast_ne_zero.2 w545103) hj, fun i => ?_⟩
  have e : (d0 : ℂ) / (S.C D).θ 3 y j * (S.C D).θ 3 y i = (d0 : ℂ) * ((S.C D).θ 3 y i / (S.C D).θ 3 y j) := by ring
  rw [e]
  refine ⟨(IntermediateField.adjoin ℚ T).mul_mem (intCast_mem _ _) (mem i j), w060453 i, fun σ => ?_⟩
  rw [Real.exp_log (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i)])]
  have h1 : C i ≤ ∑ i, |C i| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg (C i)) (Finset.mem_univ i))
  linarith [hC i σ]

def w391856 : Prop := ∀ D : w063846, w926680.v782114 D → ∃ b : ℕ, ∀ (x : w295602 D.n ℝ) (δ : w427199 D.n ℚ) (N : ℕ), D.Hom D δ → w692049.w962158 N δ →
  x ∈ D.X → (∀ y ∈ D.X, W.w039537 δ y = y ↔ y = x) →
    ∃ t : w295602 D.n ℤ, E.w290982 D ⊤ t x ∧ |t ⬝ᵥ w825663 D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ)

theorem w904763 (D : w063846) : D.w481399 ⊥ = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  refine (Submodule.mem_iInf _).2 fun z => (Submodule.mem_iInf _).2 fun hz => ?_
  rw [(Submodule.mem_bot ℚ).1 hz]
  simp [LinearMap.mem_ker, ad]

theorem w515568 (w109143 : w810138.F.w410957) (w059456 : w581521.F.w406020) (w858088 : w581521.F.w600746) (w524655 : w391856) : w869455 S := by
  intro w264421 D cr
  obtain ⟨c, hc⟩ := w264421 D cr
  obtain ⟨b, hb⟩ := w524655 D cr
  obtain ⟨y, k, η, w660186, hh⟩ := w885575 S w109143 w059456 w858088 D
  have hη : 0 ≤ η := hh.1
  have hA : 0 ≤ (Module.finrank ℚ k : ℝ) + η := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (Module.finrank ℚ k : ℝ) + η + 3 ≤ 2 ^ m :=
    ⟨⌈(Module.finrank ℚ k : ℝ) + η + 3⌉₊, (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)⟩
  refine ⟨(m + b) * c, fun x δ N hδ hN hx hfix => ?_⟩
  obtain ⟨t, hp, ht⟩ := hb x δ N hδ hN hx hfix
  have key := hc y k η ⊥ t x ((N + 2) ^ b) w660186 hh ⟨v286093.w536226 w660186.1, fun _ _ _ => bot_le⟩
    ⟨by positivity, fun a => ⟨0, (Submodule.mem_bot ℚ).2 (funext fun i => by simp [w684624]), fun z hz => by simp [(Submodule.mem_bot ℚ).1 hz]⟩⟩
    ⟨0, Submodule.zero_mem _, fun b' _ => by rw [w904763]; exact Submodule.mem_sup_right Submodule.mem_top⟩
    ⟨hx, by rw [w904763]; exact w581521.L.w889875⟩ (by rw [w904763]; exact hp) ht
  obtain ⟨k', -, hfin, w012825, hh', -⟩ := key
  have hN2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by have := N.cast_nonneg (α := ℝ); linarith
  have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ b := one_le_pow₀ hN2
  have h2 : (2 : ℝ) ^ m ≤ ((N : ℝ) + 2) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  have w948457 : (Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ (m + b) := by
    push_cast
    rw [pow_add]
    nlinarith
  have hX : ((Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2) ^ c ≤ ((N : ℝ) + 2) ^ ((m + b) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) w948457 c
  refine ⟨k', w012825, ?_, ?_⟩
  · have := hfin.trans hX
    exact_mod_cast this
  · obtain ⟨-, s, hs, hs'⟩ := hh'
    refine ⟨by positivity, s, hs, fun i => ⟨(hs' i).1, (hs' i).2.1, fun σ => ((hs' i).2.2 σ).trans (Real.exp_le_exp.2 ?_)⟩⟩
    push_cast at hX ⊢
    exact hX

section w524655
variable {D : w063846}

def w040362 (δ : w427199 D.n ℚ) : w508236 D.n := LinearMap.ker (δ - 1).mulVecLin

theorem w527828 {δ : w427199 D.n ℚ} {v : w295602 D.n ℚ} : v ∈ w040362 δ ↔ δ *ᵥ v = v := by
  simp [w040362, LinearMap.mem_ker, Matrix.sub_mulVec, sub_eq_zero]

theorem w194243 {δ : w427199 D.n ℚ} {y : w295602 D.n ℝ} : y ∈ w398963 (w040362 δ) ↔ W.w039537 δ y = y := by
  constructor
  · intro h
    have hle : w398963 (w040362 δ) ≤ LinearMap.eqLocus (w692049.w343542 δ).mulVecLin LinearMap.id := w581521.L.w934931.2 fun v w573381 => by
      show w692049.w343542 δ *ᵥ w729349 v = w729349 v
      have e : w692049.w343542 δ *ᵥ w729349 v = w729349 (δ *ᵥ v) := by
        funext i
        simp [w692049.w343542, w729349, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [e, w527828.1 w573381]
    exact hle h
  · intro h
    refine w581521.L.w990276.2 fun φ => w527828.2 ?_
    rw [← w581521.L.w717446]
    exact congrArg (φ ∘ ·) h

theorem w172007 : w729349 (0 : w295602 D.n ℚ) = 0 := funext fun i => by simp [w729349]

theorem w747995 (δ : w427199 D.n ℚ) (x : w295602 D.n ℝ) (hxp : x ∈ w715738 D.L) (hxV : x ∈ w398963 (w040362 δ)) (j₀ : ℕ)
    (w800715 : ∀ j < j₀, ∀ a ∈ w040362 δ, MvPolynomial.eval a (w616231 D.L j) = 0) (t : w295602 D.n ℤ)
    (htV : E.w290982 D (w040362 δ) t x) (hP : MvPolynomial.eval (w684624 t) (w616231 D.L j₀) ≠ 0) : E.w290982 D ⊤ t x := by
  refine ⟨Submodule.mem_top, fun a _ ha => ?_⟩
  have w767979 : ad D.L ℝ x *ᵥ w729349 (w684624 t) = 0 := htV.2 _ htV.1 (w581521.L.w567354 _)
  have htx : ad D.L ℝ (w729349 (w684624 t)) *ᵥ x = 0 := by rw [w581521.L.w605519, w767979, neg_zero]
  have w733085 : w729349 (w684624 t) ∈ w398963 (w040362 δ) := w581521.v286093.w990276 htV.1
  have w639332 : ∀ j : ℕ, (ad D.L ℝ (w729349 (w684624 t))).charpoly.coeff j = ((ad D.L ℚ (w684624 t)).charpoly.coeff j : ℝ) := by
    intro j
    have e : ad D.L ℝ (w729349 (w684624 t)) = (ad D.L ℚ (w684624 t)).map (Rat.castHom ℝ) :=
      (w576546 D.L (Rat.castHom ℝ) (w684624 t)).symm
    rw [e, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  have hP' : (ad D.L ℚ (w684624 t)).charpoly.coeff j₀ ≠ 0 := by
    rw [← w054753]
    first
    | exact hP
    | simpa [MvPolynomial.coe_aeval_eq_eval] using hP
    | simpa [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval] using hP
  have w159613 : ∀ a b : ℝ, (ad D.L ℝ (w729349 (w684624 t))).charpoly.natTrailingDegree ≤
      (ad D.L ℝ (a • w729349 (w684624 t) + b • x)).charpoly.natTrailingDegree := by
    intro a b
    have h1 : (ad D.L ℝ (w729349 (w684624 t))).charpoly.natTrailingDegree ≤ j₀ := by
      apply Polynomial.natTrailingDegree_le_of_ne_zero
      rw [w639332]
      exact_mod_cast hP'
    refine h1.trans (Polynomial.le_natTrailingDegree (Matrix.charpoly_monic _).ne_zero fun j hj => ?_)
    rw [← w054753]
    exact w899420 _ _ (fun a' ha' => w800715 j hj a' ha') _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ w733085) (Submodule.smul_mem _ _ hxV))
  refine w514769 D.L (w729349 (w684624 t)) x htx hxp.1 w159613 (w729349 a) ?_
  rw [w581521.L.w605519, w581521.v286093.w691207, ← w581521.v286093.w149188, ha, w172007, neg_zero]

noncomputable def w245364 (D : w063846) : ℕ := ∑ j ∈ Finset.range (D.n + 1), (w616231 D.L j).totalDegree

theorem w463910 (D : w063846) (a : w295602 D.n ℚ) : MvPolynomial.eval a (w616231 D.L D.n) ≠ 0 := by
  rw [show MvPolynomial.eval a (w616231 D.L D.n) = MvPolynomial.aeval a (w616231 D.L D.n) by
    first
    | rfl
    | simp [MvPolynomial.coe_aeval_eq_eval]]
  rw [w054753]
  have hm := Matrix.charpoly_monic (ad D.L ℚ a)
  have hd : (ad D.L ℚ a).charpoly.natDegree = D.n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h1 := hm.coeff_natDegree
  rw [hd] at h1
  rw [h1]
  exact one_ne_zero

theorem w506958 (D : w063846) : ∃ c : ℕ, ∀ (x : w295602 D.n ℝ) (δ : w427199 D.n ℚ) (B : ℕ), D.Hom D δ → x ∈ D.X →
    (∀ y ∈ D.X, W.w039537 δ y = y ↔ y = x) → w234091.w591806 (w040362 δ) B →
      ∃ t : w295602 D.n ℤ, E.w290982 D ⊤ t x ∧ ∀ i, |t i| ≤ (B + w245364 D + 2) ^ c := by
  classical
  obtain ⟨c, hc⟩ := w581521.w209888.w417231.w727795 D
  refine ⟨c, fun x δ B hδ hx hfix w292968 => ?_⟩
  have hxV : x ∈ w398963 (w040362 δ) := w194243.2 ((hfix x hx).2 rfl)
  have ex : ∃ j, ∃ a ∈ w040362 δ, MvPolynomial.eval a (w616231 D.L j) ≠ 0 :=
    ⟨D.n, 0, Submodule.zero_mem _, w463910 D 0⟩
  have w095346 := Nat.find_spec ex
  have hle : Nat.find ex ≤ D.n := Nat.find_min' ex ⟨0, Submodule.zero_mem _, w463910 D 0⟩
  have w800715 : ∀ j < Nat.find ex, ∀ a ∈ w040362 δ, MvPolynomial.eval a (w616231 D.L j) = 0 := by
    intro j hj a ha
    by_contra w713276
    exact Nat.find_min ex hj ⟨a, ha, w713276⟩
  have hsub : D.Sub (w040362 δ) := fun u hu u' hu' => w527828.2 (by
    rw [Matrix.mulVec_mulVec, hδ.1 u, ← Matrix.mulVec_mulVec, w527828.1 hu, w527828.1 hu'])
  have w504272 : D.w496948 (w040362 δ) x := by
    refine ⟨hx, hsub, fun u hu => ?_⟩
    have key : ∀ y ∈ w398963 (w040362 δ), ad D.L ℝ y *ᵥ w729349 u ∈ w398963 (w040362 δ) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, w573381, rfl⟩ := hy
        rw [w581521.v286093.w691207, ← w581521.v286093.w149188]
        exact w581521.v286093.w990276 (hsub v w573381 u hu)
      | zero => simp [w581521.L.w611040]
      | add y z _ _ hy hz =>
        rw [w581521.L.w512220, Matrix.add_mulVec]
        exact Submodule.add_mem _ hy hz
      | smul r y _ hy =>
        rw [w581521.L.w758509, Matrix.smul_mulVec]
        exact Submodule.smul_mem _ _ hy
    exact key x hxV
  have hκ : (w616231 D.L (Nat.find ex)).totalDegree ≤ w245364 D :=
    Finset.single_le_sum (f := fun j => (w616231 D.L j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
  obtain ⟨t, x', hx', w847660, w462405, w700477⟩ := hc (w040362 δ) x B (w245364 D) _ w504272 w292968 hκ w095346
  have e : x' = x := by
    refine (hfix x' hx'.1).1 (w194243.1 ?_)
    have := Submodule.add_mem _ hx'.2 hxV
    rwa [sub_add_cancel] at this
  subst e
  exact ⟨t, w747995 δ x' (connectedComponentIn_subset _ _ hx) hxV _ w800715 t w847660 w462405, w700477⟩
end w524655

end w581521.w209888
