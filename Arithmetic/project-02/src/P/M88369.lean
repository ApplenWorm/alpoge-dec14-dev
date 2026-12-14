import P.M39549

namespace w439130.w902588.Pair

open Module w094157

theorem w870789 : w946554 := by
  intro hL hS k F F' _ _ _ _ _ _ _ X X' g U w513829 hdim E E' hE w745764
  classical
  have hM := hL.w633397
  have hA := hL.w252861
  have hC := hL.w041664
  have hV := hL.w701526
  obtain ⟨n, p, hp, hp1, hp2⟩ := hS k F F' X X' g U w513829 hdim
  have : Module.Finite k U := Module.finite_of_finrank_pos (by omega)
  have := hL.w807625 k F
  have := hL.w807625 k F'
  have hfin : ((E.support : Set (w877358 k F)) ∪ {P | P.v121985 p.1 ≠ 0}).Finite :=
    (Finset.finite_toSet _).union (hL.w907986 k F p.1 hp1)
  obtain ⟨x, hx⟩ := hfin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, ne_eq,
    Set.mem_ofPred_eq, not_or, not_not] at hx
  obtain ⟨w169809, hpx⟩ := hx
  have w238721 : ∀ u ∈ U, x.v494659 0 u.1 := fun u hu => by
    simpa [w169809] using (hL.w335429 k F E u.1).mp (hE (Submodule.mem_map_of_mem hu)) x
  let μ : U →ₗ[k] k :=
    { toFun := fun u => x.val (u : F × F').1
      map_add' := fun u v => by
        simp only [Submodule.coe_add, Prod.fst_add]
        exact x.v854966 hM hA hC hV (w238721 u u.2) (w238721 v v.2)
      map_smul' := fun c u => by
        simp only [Submodule.coe_smul, Prod.smul_fst, RingHom.id_apply, smul_eq_mul]
        exact v210575 hL x (w238721 u u.2) c }
  have w710571 : x.val p.1 ≠ 0 := w950957 hL x hp1 hpx
  have key : ∀ (y : w877358 k F') (w : F') (a b : k), (∀ u ∈ U, y.v494659 0 (u.2 * w)) →
      (∀ u ∈ U, a * y.val (u.2 * w) = b * x.val u.1) → b = 0 := by
    intro y w a b hw hab
    have h := (w870500 hL U x y w a b (fun u hu => ⟨w238721 u hu, hw u hu⟩) hab n p hp).2.2
    rw [hp2, zero_mul, v767216 hL, mul_zero] at h
    exact pow_eq_zero_iff'.mp ((mul_eq_zero.mp h.symm).resolve_right w710571) |>.1
  have w374607 : ∃ u0 : U, μ u0 ≠ 0 := by
    by_contra hno
    push Not at hno
    have w253539 : w877358 k F' := Classical.arbitrary _
    have h := key w253539 0 0 1 (fun u _ => by rw [mul_zero]; exact w253539.w919951 0)
      (fun u hu => by rw [zero_mul, one_mul]; exact (hno ⟨u, hu⟩).symm)
    exact one_ne_zero h
  obtain ⟨u0, hu0⟩ := w374607
  have hsurj : Function.Surjective μ := fun c =>
    ⟨(c / μ u0) • u0, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hu0]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker μ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrank
  have w321129 : finrank k ((LinearMap.ker μ).map U.subtype) = finrank k (LinearMap.ker μ) :=
    ((LinearMap.ker μ).equivMapOfInjective U.subtype U.injective_subtype).finrank_eq.symm
  have hmem : ∀ v ∈ (LinearMap.ker μ).map U.subtype, v ∈ U ∧ x.val v.1 = 0 := by
    intro v w573381
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp w573381
    exact ⟨u.2, LinearMap.mem_ker.mp hu⟩
  have w455385 : ∀ v (w573381 : v ∈ U), μ ⟨v, w573381⟩ = 0 → v ∈ (LinearMap.ker μ).map U.subtype :=
    fun v w573381 h0 => Submodule.mem_map.mpr ⟨⟨v, w573381⟩, LinearMap.mem_ker.mpr h0, rfl⟩
  have hd : v211053.v957260 (Finsupp.single x (1 : ℤ) : v211053 k F) = 1 := by
    unfold v211053.v957260
    exact Finsupp.sum_single_index rfl
  refine ⟨(LinearMap.ker μ).map U.subtype, Submodule.map_subtype_le _ _, E - Finsupp.single x 1,
    by omega, by rw [v211053.w670036, hd]; ring, ?_, ?_⟩
  · intro f hf
    obtain ⟨v, w573381, rfl⟩ := Submodule.mem_map.mp hf
    obtain ⟨hvU, w961853⟩ := hmem v w573381
    rw [hL.w335429 k F]
    intro P
    by_cases hP : P = x
    · rw [hP]
      simpa [w169809] using w915806 hL x (w238721 v hvU) w961853
    · have h1 := (hL.w335429 k F E v.1).mp (hE (Submodule.mem_map_of_mem hvU)) P
      simpa [Finsupp.single_apply, hP, Ne.symm hP] using h1
  · refine ⟨le_trans (Submodule.map_mono (Submodule.map_subtype_le _ _)) w745764.1, fun y => ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨v0, w961853, w510116, w600070⟩ := w745764.2 y
    obtain ⟨w579066, w276619, rfl⟩ := Submodule.mem_map.mp w961853
    simp only [LinearMap.snd_apply] at w510116 w600070
    have w484628 := y.w211839 hL.w477299
    set z : F' := y.v901826 ^ (E' y) with hz
    have w260390 : z ≠ 0 := zpow_ne_zero _ w484628
    have w531444 : y.v121985 z = E' y := by
      rw [hz, y.w674486 hM w484628, y.w768506 hL.w477299, mul_one]
    have w051163 : ∀ u ∈ U, y.v494659 0 (u.2 * z) := fun u hu => by
      have h1 := (hL.w335429 k F' E' u.2).mp (w745764.1 (Submodule.mem_map_of_mem hu)) y
      simpa using y.w058150 hM h1 (Or.inr w531444.ge)
    let lam : U →ₗ[k] k :=
      { toFun := fun u => y.val ((u : F × F').2 * z)
        map_add' := fun u v => by
          simp only [Submodule.coe_add, Prod.snd_add, add_mul]
          exact y.v854966 hM hA hC hV (w051163 u u.2) (w051163 v v.2)
        map_smul' := fun c u => by
          simp only [Submodule.coe_smul, Prod.smul_snd, smul_mul_assoc, RingHom.id_apply,
            smul_eq_mul]
          exact v210575 hL y (w051163 u u.2) c }
    have w585435 : ∀ u : U, (u : F × F') ∈ (LinearMap.ker μ).map U.subtype → lam u = 0 := by
      intro u hu
      change y.val ((u : F × F').2 * z) = 0
      by_cases h0 : (u : F × F').2 = 0
      · rw [h0, zero_mul, v767216 hL]
      · apply w649366 hL
        have w713276 := hno _ (Submodule.mem_map_of_mem hu) h0
        have w112245 := (hL.w335429 k F' E' (u : F × F').2).mp
          (w745764.1 (Submodule.mem_map_of_mem u.2)) y
        rw [y.w428718 h0] at w112245
        simp only [LinearMap.snd_apply] at w713276
        refine Or.inr ?_
        rw [hM k F' y _ _ h0 w260390, w531444]
        omega
    have w740422 : y.val (w579066.2 * z) ≠ 0 := by
      apply w950957 hL y (mul_ne_zero w510116 w260390)
      rw [hM k F' y _ _ w510116 w260390, w531444, w600070]
      ring
    have hab : ∀ u ∈ U, μ u0 * y.val (u.2 * z) = lam u0 * x.val u.1 := by
      intro u hu
      have h1 : μ (μ u0 • ⟨u, hu⟩ - μ ⟨u, hu⟩ • u0) = 0 := by
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
      have h2 := w585435 _ (w455385 _ (Submodule.coe_mem (μ u0 • ⟨u, hu⟩ - μ ⟨u, hu⟩ • u0)) h1)
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at h2
      have e1 : lam ⟨u, hu⟩ = y.val (u.2 * z) := rfl
      have e2 : μ ⟨u, hu⟩ = x.val u.1 := rfl
      rw [e1, e2] at h2
      rw [h2, mul_comm]
    have hb := key y z (μ u0) (lam u0) w051163 hab
    have h3 := hab w579066 w276619
    rw [hb, zero_mul] at h3
    exact w740422 ((mul_eq_zero.mp h3).resolve_left hu0)

end w439130.w902588.Pair
