import P.M43994
import P.M87713
set_option autoImplicit false

namespace w901613.C
open E291425 IntermediateField
noncomputable section
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [w030724 k Φ]
  [Field E] [Algebra k E] [w030724 k E] [Field L] [Algebra k L] [w030724 k L]

theorem w446313 [Algebra E L] [IsScalarTower k E L] : ∃ T : L →ₗ[E] E, ∀ (v : w877358 k L) (w : L), w ≠ 0 → v.v121985 w = 0 →
    (∀ v', v' ≠ v → v163401 (IsScalarTower.toAlgHom k E L) v' = v163401 (IsScalarTower.toAlgHom k E L) v → v'.w961495 w 1) →
      T w ≠ 0 ∧ v.v121985 (algebraMap E L (T w)) = 0 := by
  classical
  have e0 : Module.finrank E L = v857391 (IsScalarTower.toAlgHom k E L) := Algebra.finrank_eq_of_equiv_equiv
    (IsScalarTower.toAlgHom k E L).equivFieldRange.toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  haveI : FiniteDimensional E L := Module.finite_of_finrank_pos (e0 ▸ w470525 _)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let M := IntermediateField.normalClosure E L (AlgebraicClosure L)
  haveI : IsGalois E M := {}
  haveI : w030724 k M := by
    obtain ⟨t, h1, -⟩ := w030724.out (k := k) (Φ := E)
    have := (w230711 (k := k) (Φ := E)).1
    have : Algebra.EssFiniteType k M := .comp k E M
    have h2 : Transcendental k (algebraMap E M t) := (transcendental_algebraMap_iff (algebraMap E M).injective).2 h1
    refine ⟨_, h2, w091061 ?_ h2⟩
    rw [← trdeg_add_eq k E, trdeg_eq_zero (R := E) (A := M), add_zero]
    exact w230711.2
  let ψ : (M ≃ₐ[E] M) → (L →ₐ[k] M) := fun σ =>
    ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).restrictScalars k
  have p2 : ∀ σ, (ψ σ).comp (IsScalarTower.toAlgHom k E L) = IsScalarTower.toAlgHom k E M := fun σ =>
    AlgHom.ext ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).commutes
  refine ⟨Algebra.trace E M ∘ₗ (IsScalarTower.toAlgHom E L M).toLinearMap, fun v w w579066 h0 h => ?_⟩
  obtain ⟨c, hc⟩ := v.w280025 ((w016844 v le_rfl).2 h0.ge)
  have c0 : c ≠ 0 := fun e => by
    rw [e, map_zero, sub_zero, v.v364476 w579066] at hc
    omega
  obtain ⟨W, rfl⟩ := w318696 (ψ 1) v
  have h1 := w877358.w961495.v078602 (v := W) (s := Finset.univ) (n := 1) (u := fun σ => ψ σ (w - algebraMap k L
      (if v163401 (ψ σ) W = v163401 (ψ 1) W then c else 0))) fun σ _ => (w774954 _ _ _).2 (by
    split_ifs with e
    · rwa [e]
    · rw [map_zero, sub_zero]
      exact h _ e (by rw [← w113080, ← w113080, p2, p2]))
  have h2 : ∑ σ, ψ σ w = ψ 1 (algebraMap E L (Algebra.trace E M (algebraMap L M w))) :=
    (trace_eq_sum_automorphisms (K := E) (algebraMap L M w)).symm.trans (AlgHom.congr_fun (p2 1) _).symm
  simp only [map_sub, AlgHom.commutes, Finset.sum_sub_distrib] at h1
  rw [h2, ← map_sum, ← (ψ 1).commutes, ← map_sub, w774954, ← Finset.sum_filter, Finset.sum_const] at h1
  have h3 : (Finset.univ.filter fun σ => v163401 (ψ σ) W = v163401 (ψ 1) W).card • c ≠ 0 :=
    smul_ne_zero (Finset.card_ne_zero.2 ⟨1, by simp⟩) c0
  change Algebra.trace E M (algebraMap L M w) ≠ 0 ∧ w877358.v121985 _ (algebraMap E L (Algebra.trace E M (algebraMap L M w))) = 0
  generalize Algebra.trace E M (algebraMap L M w) = t at h1
  have h4 : ¬ (v163401 (ψ 1) W).w961495 (algebraMap E L t) 1 := fun e => 
    h3 ((v163401 (ψ 1) W).w209885.1 (by simpa only [sub_sub_cancel] using e.v121055 h1))
  have h5 := (w016844 _ le_rfl).1 (w690124.w445515 h1)
  rw [w877358.w520643, not_or] at h4
  exact ⟨fun e => h4.1 (by rw [e, map_zero]), by omega⟩

variable {O : w877358 k Φ} {a b x : Φ}
theorem v040221 (hb : b ≠ 0) (h : O.w961495 a (O.v121985 b)) : ∃ c : k, O.w961495 (a - c • b) (O.v121985 b + 1) := by
  obtain ⟨α, hα⟩ := O.w280025 (u := a * b⁻¹) (by simpa using h.mul (O.w271392 b⁻¹))
  have h2 := hα.mul (O.w271392 b)
  rw [sub_mul, inv_mul_cancel_right₀ hb, ← Algebra.smul_def, add_comm] at h2
  exact ⟨α, h2⟩
theorem w799124.le (h : w799124 O a) : O.v121985 a ≤ 0 := by_contra fun n => by
  obtain ⟨c, rfl⟩ := h.const (not_le.1 n).le
  simp at n
omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w799124.mul (h : w799124 O a) (h' : w799124 O b) : w799124 O (a * b) := fun v w573381 => (h v w573381).mul (h' v w573381)
omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w799124.pow (h : w799124 O a) (n : ℕ) : w799124 O (a ^ n) := fun v w573381 => by simpa using (h v w573381).pow n
omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w014574.v121055 (h : w014574 O x) (c : k) : w014574 O (x - algebraMap k Φ c) ∧ O.v121985 (x - algebraMap k Φ c) = O.v121985 x ∧
    x - algebraMap k Φ c ≠ 0 := by
  obtain ⟨h1, h2⟩ := h.w255389 one_ne_zero (-c)
  rw [one_smul, map_neg, ← sub_eq_add_neg] at h1 h2
  exact ⟨h1, h2, fun e => by simpa [e] using h1.neg⟩
theorem w014574.clear (h : w014574 O x) (u : Φ) : ∃ p, p ≠ 0 ∧ w799124 O p ∧ w799124 O (p * u) ∧ O.v121985 x ∣ O.v121985 p := by
  classical
  choose! c hc using fun v (w573381 : v ≠ O) => v.w280025 (h.reg v w573381)
  have w450000 := fun v => pow_ne_zero (-v.v121985 u).toNat (h.v121055 (c v)).2.2
  have w456038 : ∀ (s : Finset (w877358 k Φ)), w799124 O (∏ v ∈ s, (x - algebraMap k Φ (c v)) ^ (-v.v121985 u).toNat) := fun s v w573381 => by
    simpa using w877358.w961495.v227210 (s := s) (n := fun _ => 0) fun w _ => (h.v121055 (c w)).1.reg.pow _ v w573381
  refine ⟨_, Finset.prod_ne_zero_iff.2 fun v _ => w450000 v, w456038 (w113498 u).toFinset, fun v w573381 => ?_, ?_⟩
  · by_cases e : v.v121985 u = 0
    · exact (w456038 _ v w573381).mul ((w016844 v le_rfl).2 e.ge)
    rw [← Finset.mul_prod_erase _ _ ((w113498 u).mem_toFinset.2 e)]
    exact ((((hc v w573381).pow _).mul (w456038 _ v w573381)).mul (v.w271392 u)).mono (by omega)
  · rw [O.w656026 _ _ fun v _ => w450000 v]
    exact Finset.dvd_sum fun v _ => by rw [O.v182947, (h.v121055 _).2.1]; exact dvd_mul_left _ _
theorem w014574.w348245 (h : w014574 O x) {v : w877358 k Φ} (w573381 : v ≠ O) {u : Φ} (hu : v.w961495 u 0) :
    ∃ s, s ≠ 0 ∧ v.v121985 s = 0 ∧ w799124 O s ∧ w799124 O (u * s) := by
  obtain ⟨b, s, h1, h2, h3, rfl⟩ := v.w340079 (O.w865027 h.neg.ne) (h.reg v w573381) hu
  have h4 : w799124 O s := fun w hw => w.w311891 (h.reg w hw) h2
  have h5 : ¬ v.w961495 s 1 := fun e => by simpa [w877358.w520643] using e.v121055 h3
  have w911673 := (w016844 v le_rfl).1 (h4 v w573381)
  rw [w877358.w520643, not_or] at h5
  exact ⟨s, h5.1, by omega, h4, fun w hw => w.w311891 (h.reg w hw) h1⟩
theorem w014574.w628094 (h : w014574 O x) {v : w877358 k Φ} (w573381 : v ≠ O) (n : ℕ) (u : Φ) (s : Finset (w877358 k Φ)) :
    ∃ b, b ≠ 0 ∧ w799124 O b ∧ v.v121985 b = n ∧ ∀ w ∈ s, w ≠ O → w ≠ v → w.w961495 (u * b) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨s, a1, a2, -, a3⟩ := h.w348245 w573381 ((v.w271392 v.w405995).mono (by simp))
    exact ⟨_, pow_ne_zero n (mul_ne_zero v.w366030 a1), a3.pow n,
      by simp [v.v232594 v.w366030 a1, a2], by simp⟩
  | insert w s _ ih =>
    obtain ⟨b, w277002, w747348, w583709, w462446⟩ := ih
    by_cases e : w ≠ O ∧ w ≠ v
    swap
    · exact ⟨b, w277002, w747348, w583709, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun p q => absurd ⟨p, q⟩ e, w462446⟩⟩
    obtain ⟨t, t1, t2⟩ : ∃ t, v.w961495 t 0 ∧ ¬ w.w961495 t 0 := by_contra fun n =>
      e.2 (w877358.v561332 fun t a => by_contra fun b => n ⟨t, a, b⟩).symm
    obtain ⟨r, a1, a2, a3, w560602⟩ := h.w348245 w573381 t1
    have w531508 : w.w961495 r 1 := w877358.w961495.v058612 (m := -1) (w560602 w e.1) t2
    refine ⟨_, mul_ne_zero w277002 (pow_ne_zero (-w.v121985 (u * b)).toNat a1), w747348.mul (a3.pow _),
      by rw [v.v232594 w277002 (pow_ne_zero _ a1), v.v182947, a2, w583709, mul_zero, add_zero], fun z hz p q => ?_⟩
    rw [← mul_assoc]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ((z.w271392 _).mul (w531508.pow _)).mono (by omega)
    · exact (w462446 z hz p q).mul (a3.pow _ z p)

theorem w014574.w454797 (h : w014574 O x) : ∃ D : Derivation k Φ Φ, D ≠ 0 ∧ O.w454797 D = 1 - O.v121985 x ∧
    ∀ (v : w877358 k Φ) (c : k), v.w961495 (x - algebraMap k Φ c) 1 → v.w454797 D = 1 - v.v121985 (x - algebraMap k Φ c) := by
  obtain ⟨D, d0, d1⟩ := w690124.w992329 (O.w865027 h.neg.ne)
  refine ⟨D, d0, ?_, fun v c e => ?_⟩
  · have := (O.w865025 d0 h.neg.ne).2
    rw [d1, O.v976526] at this
    omega
  · rw [v.v364476 (h.v121055 c).2.2] at e
    have := (v.w865025 d0 (u := x - algebraMap k Φ c) (by omega)).2
    rw [map_sub, d1, D.map_algebraMap, sub_zero, v.v976526] at this
    omega

theorem w938749 (h : w014574 O x) {l : ℕ} (hl : ∀ a, a ≠ 0 → w799124 O a → O.v121985 a ≠ -l) : w344779 k Φ ≤ 1 - l := by
  classical
  have w370229 := O.w865027 h.neg.ne
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  haveI := w084198 w370229
  haveI : w030724 k k⟮x⟯ := w326773 (t := AdjoinSimple.gen k x)
    ((transcendental_algebraMap_iff (algebraMap k⟮x⟯ Φ).injective).1 w370229) (lift_injective _ (by
      rw [lift_adjoin_simple, lift_top]; rfl))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, O.v121985 x = -m := ⟨(-O.v121985 x).toNat, by have := h.neg; omega⟩
  have m0 : 0 < m := by have := h.neg; omega
  haveI : NeZero m := ⟨m0.ne'⟩
  have fr : Module.finrank k⟮x⟯ Φ = m := by
    have := h.reg.w445574
    unfold v957260 at this
    omega
  obtain ⟨T, hT⟩ := w446313 (k := k) (E := k⟮x⟯) (L := Φ)
  obtain ⟨g, hg⟩ : ∃ g : k⟮x⟯, algebraMap _ Φ g = x := ⟨AdjoinSimple.gen k x, rfl⟩
  generalize k⟮x⟯ = F at *
  have ap : ∀ j : ZMod m, ∃ ω, (ω ≠ 0 ∧ w799124 O ω ∧ ((O.v121985 ω : ℤ) : ZMod m) = j) ∧
      ∀ a, a ≠ 0 ∧ w799124 O a ∧ ((O.v121985 a : ℤ) : ZMod m) = j → O.v121985 a ≤ O.v121985 ω := fun j => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective j
    obtain ⟨p, p0, -, p1, q, p2⟩ := h.clear (O.w405995 ^ n)
    have u0 := zpow_ne_zero n O.w366030
    obtain ⟨_, ⟨ω, a, rfl⟩, b⟩ := Int.exists_greatest_of_bdd
      (P := fun r => ∃ a, (a ≠ 0 ∧ w799124 O a ∧ ((O.v121985 a : ℤ) : ZMod m) = n) ∧ O.v121985 a = r)
      ⟨0, fun _ ⟨_, a, e⟩ => e ▸ a.2.1.le⟩ ⟨_, _, ⟨mul_ne_zero p0 u0, p1, by simp [O.v232594 p0 u0, p2, hm]⟩, rfl⟩
    exact ⟨ω, a, fun c d => b _ ⟨c, d, rfl⟩⟩
  choose ω w247127 w187560 using ap
  have sh : ∀ (n : ℤ) j, (n : ZMod m) = j → n ≤ O.v121985 (ω j) → ∃ r : ℕ, O.v121985 (x ^ r * ω j) = n := fun n j e le => by
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 (e.trans (w247127 j).2.2.symm)
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (nonneg_of_mul_nonneg_right (hq ▸ sub_nonneg.2 le) (Nat.cast_pos.2 m0))
    exact ⟨r, by rw [O.v232594 (pow_ne_zero _ x0) (w247127 j).1, O.v182947, hm]; linarith⟩
  have t1 : ∀ w, w ≠ 0 → ((O.v121985 w : ℤ) : ZMod m) = 0 → T w ≠ 0 ∧ O.v121985 (algebraMap F Φ (T w)) = O.v121985 w := by
    intro w w579066 e
    obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 e
    have z0 := zpow_ne_zero r x0
    obtain ⟨a1, a2⟩ := hT O (g ^ r • w) (by rw [Algebra.smul_def, map_zpow₀, hg]; exact mul_ne_zero z0 w579066)
      (by rw [Algebra.smul_def, map_zpow₀, hg, O.v232594 z0 w579066, O.w674486, hm, hr]; ring) fun v w573381 e => by
        have a := (w514457 (IsScalarTower.toAlgHom k F Φ) v g).1 (hg.symm ▸ h.reg v w573381 :  v.w961495 (algebraMap F Φ g) 0)
        rw [e, ← w514457, w016844 _ le_rfl] at a
        exact absurd (hg ▸ a : 0 ≤ O.v121985 x) h.neg.not_ge
    rw [map_smul, smul_eq_mul] at a1 a2
    have a3 := right_ne_zero_of_mul a1
    rw [map_mul, map_zpow₀, hg, O.v232594 z0 ((map_ne_zero _).2 a3), O.w674486, hm] at a2
    exact ⟨a3, by linarith⟩
  obtain ⟨i, hi⟩ : ∃ i, i = ((-l : ℤ) : ZMod m) := ⟨_, rfl⟩
  have key : ∀ u, u ≠ 0 → (∀ j, j ≠ i → T (u * ω j) = 0) →
      T (u * ω i) ≠ 0 ∧ O.v121985 (algebraMap F Φ (T (u * ω i))) = O.v121985 u + O.v121985 (ω i) := fun u u0 e => by
    have a := t1 (u * ω (-(O.v121985 u : ℤ))) (mul_ne_zero u0 (w247127 _).1) (by simp [O.v232594 u0 (w247127 _).1, (w247127 _).2.2])
    rwa [O.v232594 u0 (w247127 _).1, show -((O.v121985 u : ℤ) : ZMod m) = i from by_contra fun n => a.1 (e _ n)] at a
  obtain ⟨u, u0, u1, w780697⟩ : ∃ u, u ≠ 0 ∧ (∀ j, j ≠ i → T (u * ω j) = 0) ∧ T (u * ω i) = 1 := by
    obtain ⟨u, a, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
      (f := LinearMap.pi fun j : {j // j ≠ i} => T ∘ₗ LinearMap.mulRight F (ω j)) (by simp [fr, m0]))
    have b : ∀ j, j ≠ i → T (u * ω j) = 0 := fun j n => congrFun a ⟨j, n⟩
    have c := (key u u0 b).1
    exact ⟨(T (u * ω i))⁻¹ • u, smul_ne_zero (inv_ne_zero c) u0, fun j n => by rw [smul_mul_assoc, map_smul, b j n, smul_zero],
      by rw [smul_mul_assoc, map_smul, smul_eq_mul, inv_mul_cancel₀ c]⟩
  have w991243 := (key u u0 u1).2
  rw [w780697, map_one, O.v976526] at w991243
  have u4 : O.v121985 (ω i) ≤ -l - m := by
    have a : O.v121985 (ω i) < -l := by_contra fun n =>
      let ⟨r, e⟩ := sh _ i hi.symm (not_lt.1 n)
      hl _ (mul_ne_zero (pow_ne_zero r x0) (w247127 i).1) ((h.reg.pow r).mul (w247127 i).2.1) e
    have := Int.le_of_dvd (sub_pos.2 a) ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 ((w247127 i).2.2.trans hi))
    omega
  have sp : ∀ (N : ℕ) b, w799124 O b → O.w961495 b (1 - N) → w799124 O (algebraMap F Φ (T (u * b))) := by
    intro N
    induction N with
    | zero =>
      intro b r e
      rw [(O.w520643.1 e).resolve_right (by have := r.le; omega), mul_zero, map_zero, map_zero]
      exact fun v _ => v.w874764 _
    | succ N ih =>
      intro b r e
      by_cases e' : O.w961495 b (1 - N)
      · exact ih b r e'
      rw [w877358.w520643, not_or] at e'
      obtain ⟨n, hn⟩ := sh _ _ rfl (w187560 _ b ⟨e'.1, r, rfl⟩)
      generalize ((O.v121985 b : ℤ) : ZMod m) = j at hn
      obtain ⟨c, hc⟩ := v040221 (mul_ne_zero (pow_ne_zero n x0) (w247127 j).1) (hn ▸ O.w271392 b)
      have a := ih _ (fun v w573381 => (r v w573381).v121055 (((h.reg.pow n).mul (w247127 j).2.1 v w573381).smul c))
        (hc.mono (by rw [O.v364476 e'.1] at e; omega))
      have q : u * b = u * (b - c • (x ^ n * ω j)) + (algebraMap k F c * g ^ n) • (u * ω j) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, hg, ← IsScalarTower.algebraMap_apply]; ring
      rw [q, map_add, map_smul, map_add, smul_eq_mul, map_mul (algebraMap F Φ), map_mul (algebraMap F Φ), map_pow, hg,
        ← IsScalarTower.algebraMap_apply]
      refine fun v w573381 => (a v w573381).add (((v.w133803 c).mul (h.reg.pow n v w573381)).mul (n := 0) ?_)
      by_cases w828903 : j = i
      · rw [w828903, w780697, map_one]; exact v.w520859
      · rw [u1 j w828903, map_zero]; exact v.w874764 _
  obtain ⟨D, d0, d1, d2⟩ := h.w454797
  have loc : ∀ v, v ≠ O → v.w454797 D ≤ v.v121985 u := fun v w573381 => by_contra fun n => by
    obtain ⟨c, hc⟩ := v.w280025 (h.reg v w573381)
    have p0 := (h.v121055 c).2.2
    have e : algebraMap F Φ (g - algebraMap k F c) = x - algebraMap k Φ c := by
      rw [map_sub, hg, ← IsScalarTower.algebraMap_apply]
    obtain ⟨b, w277002, w747348, w583709, w462446⟩ := h.w628094 w573381 (-v.v121985 (x - algebraMap k Φ c) - v.v121985 u).toNat u (w113498 u).toFinset
    rw [d2 v c hc] at n
    obtain ⟨a1, a2⟩ := hT v ((g - algebraMap k F c) • (u * b))
      (by rw [Algebra.smul_def, e]; exact mul_ne_zero p0 (mul_ne_zero u0 w277002))
      (by rw [Algebra.smul_def, e, v.v232594 p0 (mul_ne_zero u0 w277002), v.v232594 u0 w277002, w583709]; omega) fun w hw q => by
        have a := (w774954 (IsScalarTower.toAlgHom k F Φ) v _).1 (e.symm ▸ hc : v.w961495 (algebraMap F Φ _) 1)
        rw [← q, ← w774954] at a
        have a' : w.w961495 (x - algebraMap k Φ c) 1 := e ▸ a
        have w090870 : w ≠ O := fun z => by
          rw [z, O.v364476 p0, (h.v121055 c).2.1] at a'
          omega
        rw [Algebra.smul_def, e]
        refine a'.mul (n := 0) ?_
        by_cases z : w.v121985 u = 0
        · exact ((w016844 w le_rfl).2 z.ge).mul (w747348 w w090870)
        · exact w462446 w ((w113498 u).mem_toFinset.2 z) w090870 hw
    have a3 := hc.mul (sp (1 - O.v121985 b).toNat b w747348 ((O.w271392 b).mono (by omega)) v w573381)
    rw [← e, ← map_mul, ← smul_eq_mul, ← map_smul T, v.v364476 ((map_ne_zero _).2 a1)] at a3
    omega
  have f1 : Function.HasFiniteSupport fun v : w877358 k Φ => v.v121985 u := w113498 u
  have f2 : Function.HasFiniteSupport fun v : w877358 k Φ => if v = O then 1 - (l : ℤ) else 0 :=
    (Set.finite_singleton O).subset fun v w573381 => by_contra fun n => w573381 (if_neg n)
  rw [w269544 d0]
  refine (finsum_le_finsum' (w148877 D) (f1.add f2) fun v => ?_).trans (le_of_eq ?_)
  · change _ ≤ v.v121985 u + ite _ _ _
    split_ifs with e
    · rw [e]; omega
    · simpa using loc v e
  · exact (finsum_add_distrib f1 f2).trans (by rw [w833213, zero_add, finsum_eq_single _ O fun v w573381 => if_neg w573381, if_pos rfl])

theorem w982142 (h : w014574 O x) (h1 : O.v121985 x = -1) : w344779 k Φ = 2 := by
  obtain ⟨D, d0, d1, d2⟩ := h.w454797
  rw [w269544 d0, finsum_eq_single _ O fun v w573381 => ?_, d1, h1]
  · rfl
  obtain ⟨c, hc⟩ := v.w280025 (h.reg v w573381)
  obtain ⟨T, t1, t2⟩ := w881394 (k := k) (x - algebraMap k Φ c)
  rw [(h.v121055 c).1.reg.w445574, (h.v121055 c).2.1, h1] at t2
  rw [d2 v c hc]
  rw [v.v364476 (h.v121055 c).2.2] at hc
  have := Finset.single_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v).2 hc)
  omega

end
end w901613.C
