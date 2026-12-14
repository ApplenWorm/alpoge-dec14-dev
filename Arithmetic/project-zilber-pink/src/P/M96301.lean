import P.M05726

set_option autoImplicit false
noncomputable section
namespace w581521.w624951.w562731
open Matrix Complex Polynomial w581521.L w581521.H w581521.H.w543396
open w581521.N.w334136 (w224615 w703345)
open w399838 (A w524132)
open w399838.w693945 (up w641148 w220534 w743159)
variable {D : w063846} {y : w295602 D.n ℝ}

set_option maxHeartbeats 800000 in
theorem w940603 (w109143 : w810138.F.w781405) (kf : w399838.w624951.w225665) (w844389 : w399838.w624951.w687109) {R N₀ : ℕ} (sd : w399838.w224615 D R) (w093081 : w399838.w561525.w145145 D R y) (w314287 : 0 < N₀)
    (w018519 : N₀ ≤ R) {K : w870640} [FiniteDimensional ℚ K] [IsGalois ℚ K] (rk : Module.finrank ℚ K ≤ A 9 R) (w182341 : I ∈ K)
    (w484959 : ∀ i, v337716 y i ∈ K) (θ : K) (t0 : w399838.w123946 (A 1 R) θ) (t1 : IsIntegral ℤ θ)
    (t2 : Function.Injective fun τ : K ≃ₐ[ℚ] K => (τ θ : ℂ)) : ∃ c ≤ A 60 R, ∀ Z N : ℕ, 2 ≤ Z →
    0 < N → N ≤ 2 ^ Z → ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧
      O.valuation (l : ℂ) < 1 ∧ O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, w387423 D q g ∧ v481252 D g y = y ∧
        (∀ i j, w224615 K q (v083616 g i j)) ∧ (∀ v, (∀ σ : ℂ ≃+* ℂ, w205455 D y (σ ∘ v)) → ∃ l, w224615 K q l ∧ v083616 g *ᵥ v = l • v) ∧
        Commute (v083616 g) (D.w046811 y) ∧
        Module.End.IsSemisimple (toLinAlgEquiv' (v083616 g)) ∧ ∃ π, ∃ H ∈ v152324 _ O.toSubring, ∃ H' ∈ v152324 _ O.toSubring, π ≠ 0 ∧
          O.valuation (σ π) < 1 ∧ H * H' = 1 ∧ v083616 g = H * (v665522 D y π).map σ ∧ v083616 g⁻¹ = (v665522 D y π⁻¹).map σ * H' ∧
          (D.v132842 y).map σ ∈ v152324 _ O.toSubring ∧ (D.pm y).map σ ∈ v152324 _ O.toSubring := by
  have c := w093081.1
  have w774495 := sd.1
  have nR : D.n ≤ R := sd.2.1.1
  obtain ⟨s, sl, w456038, w475049, w303567⟩ := w506182 w109143 c K w182341 w484959
  replace sl := sl.trans rk
  have w398963 := w273287 K
  have w246276 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ t1
  have w575353 : ∀ τ : K ≃ₐ[ℚ] K, IsIntegral ℤ (τ θ : ℂ) ∧ aeval (τ θ : ℂ) (minpoly ℤ θ) = 0 := fun τ =>
    ⟨t1.map ((K.val.comp (τ : K →ₐ[ℚ] K)).restrictScalars ℤ), (aeval_algHom_apply
      ((K.val.comp (τ : K →ₐ[ℚ] K)).restrictScalars ℤ) θ _).trans (by rw [minpoly.aeval, map_zero])⟩
  have r1 : ∀ (O : ValuationSubring ℂ) (a : ℤ), O.valuation ((minpoly ℤ θ).eval a : ℤ) < 1 →
      ∃ τ : K ≃ₐ[ℚ] K, O.valuation (a - τ θ) < 1 := fun O a h => by
    by_contra! k
    have e := congrArg (fun z : K => O.valuation z) ((Normal.splits inferInstance θ).eval_eq_prod_roots_of_monic
      ((minpoly.monic (t1.tower_top (A := ℚ))).map (algebraMap ℚ K)) a)
    refine h.not_ge (le_of_le_of_eq ?_ (e.symm.trans (congrArg O.valuation ?_)))
    · refine Multiset.prod_induction (fun z : K => 1 ≤ O.valuation z) _ (fun a b p q => (one_le_mul p q).trans_eq
        (map_mul _ _ _).symm) (map_one _).ge (Multiset.forall_mem_map_iff.2 fun r m => ?_)
      obtain ⟨τ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic θ)
        ((eval_map_algebraMap _ r).symm.trans (isRoot_of_mem_roots m))
      exact k τ
    · rw [w246276, Polynomial.map_map, eval_intCast_map, eq_intCast]
      rfl
  obtain ⟨fd, w425014⟩ : (minpoly ℤ θ).natDegree ≤ A 1 R ∧ ∀ z : ℂ, aeval z (minpoly ℤ θ) = 0 → w399838.w123946 (A 1 R) z := by
    obtain ⟨P, P0, w047994, w260135, w645496⟩ := t0
    have w269440 := minpoly.isIntegrallyClosed_dvd t1 w645496
    exact ⟨(natDegree_le_of_dvd w269440 P0).trans w047994, fun z e => ⟨P, P0, w047994, w260135, aeval_eq_zero_of_dvd_aeval_eq_zero w269440 e⟩⟩
  have w097175 := minpoly.monic t1
  have w613781 := minpoly.natDegree_pos t1
  clear w246276
  generalize minpoly ℤ θ = f at w575353 r1 fd w425014 w097175 w613781
  obtain ⟨c₁, c1, h1⟩ := w844389 (A 4 R) f (w641148 w774495) (up fd) (v182749 w774495 w097175 fd w425014) w097175 w613781
  replace c1 : c₁ ≤ A 34 R := c1.trans_eq w399838.w693945.w400815
  obtain ⟨T, w276988, w298886, w249014, w744003⟩ : ∃ T ≤ A 4 R, f.natDegree ≤ T ∧ (∀ i, |f.coeff i| ≤ T) ∧ ∀ z : ℂ, aeval z f = 0 → ‖z‖ + 1 ≤ T :=
    ⟨_, le_rfl, up fd, v182749 w774495 w097175 fd w425014, fun z e => by
      have u := (w399838.K.v783589.w085240 _ z (w425014 z e)).1
      have v : ((A 1 R + 2 : ℕ) : ℝ) ≤ A 4 R := Nat.cast_le.2 (up (w399838.w693945.ad w774495 le_rfl (w220534 w774495 (by decide))))
      push_cast at v
      linarith⟩
  obtain ⟨N₁, N2, w966260, sk⟩ : ∃ N₁ ≤ A 4 R, 0 < N₁ ∧ ∀ z ∈ K, w399838.w123946 (A 2 R) z → w224615 K N₁ z :=
    ⟨_, w399838.w693945.w249014 w774495 (w399838.w693945.ad w774495 le_rfl (w220534 w774495 (by decide))), Nat.factorial_pos (A 2 R + 1),
      fun z m h => ⟨m, ((kf _ (w641148 w774495)).2.2.1 z h).2⟩⟩
  have h2 := fun i j => And.intro (sk _ (w456038 i j).1 (w399838.w624951.w151915 sd w093081.2 i j).1) (sk _ (w456038 i j).2 (w399838.w624951.w151915 sd w093081.2 i j).2)
  have h3 := fun τ τ' : K ≃ₐ[ℚ] K => (sk _ (inv_mem (sub_mem (τ θ).2 (τ' θ).2))
    (w399838.w060607.w128281 (w399838.w624951.w043480 w774495 (w425014 _ (w575353 τ).2) (w425014 _ (w575353 τ').2)))).2.1
  obtain ⟨e₀, w465394, he₀⟩ : ∃ e ≤ A 35 R, (1 + N₀ * N₁ + 1) * c₁ = e := ⟨_, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, rfl⟩
  obtain ⟨e₂, E2, he₂⟩ : ∃ e ≤ A 40 R, e₀ + ((T + 1) * T + e₀ * T + (T + e₀ + 1)) + 1 = e := ⟨_, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, rfl⟩
  refine ⟨((T + 1) * T + e₂ * T + (2 + e₂) + 2 + N₁ + 2 + 2 + (D.n + 1)) * s.length, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun Z N z n0 n1 => ?_⟩
  have w747348 : N₀ * N₁ < 2 ^ (N₀ * N₁) := Nat.lt_two_pow_self
  obtain ⟨l, a₀, l1, w079641, w166225, a1, a2, a3⟩ := h1 (Z + N₀ * N₁) (N * (N₀ * N₁) : ℕ) (by omega) (by positivity) (by
    rw [Nat.abs_cast, pow_add]; exact_mod_cast Nat.mul_le_mul n1 w747348.le)
  rw [Int.natCast_dvd_natCast] at w166225
  obtain ⟨a, w592850, w560602, w531508⟩ := w905812 w298886 w249014 z (e := e₀) (x := a₀) (by
    rw [← Int.natCast_natAbs] at a1
    rw [← he₀, pow_mul]
    exact le_trans (by exact_mod_cast a1) (Nat.pow_le_pow_left (v180813 z (pow_one Z).ge (w794211 z (N₀ * N₁))) c₁)) a2
  rw [he₂] at w560602
  replace a3 := a3.trans w531508
  have hs : ∀ w : ℂ, aeval w f = 0 → 1 ≤ ‖a - w‖ ∧ ‖a - w‖ ≤ (2 * a.natAbs : ℕ) := fun w e => by
    have u := w744003 w e
    have v : (T : ℝ) ≤ a.natAbs := Nat.cast_le.2 w592850
    have x : ‖(a : ℂ)‖ = a.natAbs := by rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨by linarith [norm_sub_norm_le (a : ℂ) w], by linarith [norm_sub_le (a : ℂ) w]⟩
  replace a2 : f.eval a ≠ 0 := fun e => by
    have := (hs a ((aeval_algebraMap_apply_eq_algebraMap_eval a f).trans (by rw [e, map_zero]))).1
    rw [sub_self, norm_zero] at this
    exact this.not_gt one_pos
  clear a1 w531508
  obtain ⟨m₀, hm⟩ : ∃ m₀, (f.eval a).natAbs * (2 * a.natAbs) = m₀ := ⟨_, rfl⟩
  have m0 : 0 < m₀ := hm ▸ mul_pos (Int.natAbs_pos.2 a2) (by omega)
  obtain ⟨O, w802905, w538570, w179563⟩ := w031609 l1
  have v1 := w538570 N₁ fun d => w166225 ((d.mul_left _).mul_left _)
  have io : ∀ (σ : ℂ ≃+* ℂ) (x : ℂ), IsIntegral ℤ (N₁ * x) → σ x ∈ O := fun σ x h => (O.valuation_le_one_iff _).1 (by
    simpa [v1] using (O.valuation_le_one_iff _).2 (w179563 _ (h.map σ.toRingHom.toIntAlgHom)))
  have w603763 : ∀ σ : ℂ ≃+* ℂ, D.v132842 y ∈ v152324 _ (O.toSubring.comap σ.toRingHom) ∧ D.pm y ∈ v152324 _ (O.toSubring.comap σ.toRingHom) :=
    fun σ => ⟨w867539.2 fun i j => io σ _ (h2 i j).1.2.1, w867539.2 fun i j => io σ _ (h2 i j).2.2.1⟩
  obtain ⟨τ₀, h0⟩ := r1 O a (by
    obtain ⟨b, e⟩ := a3
    rw [e, Int.cast_mul, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (intCast_mem _ b))).trans_lt w802905)
  have q0 : 0 < m₀ * 2 * N₁ * 2 * 2 * (D.n + 1) := by positivity
  have w293545 : m₀ ∣ m₀ * 2 * N₁ * 2 * 2 * (D.n + 1) := ⟨2 * N₁ * 2 * 2 * (D.n + 1), by ring⟩
  refine ⟨l, (m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length, O, l1, by have := mul_pos w314287 w966260; omega, fun d => w166225 (d.mul_right _),
    dvd_pow ((hm ▸ (Int.natCast_dvd.1 a3).mul_right _ : l ∣ m₀).trans w293545) (w475049 1).exists.choose.pos.ne', pow_pos q0 _,
    (Nat.pow_le_pow_left (v504839 (v504839 (v504839 (v504839 (v504839 (hm.ge.trans (v504839 (w717619 w298886 w249014 z w560602) (v504839 (w794211 z 2) w560602))) (w794211 z 2)) (w794211 z _)) (w794211 z 2))
      (w794211 z 2)) (w794211 z _)) _).trans_eq (pow_mul ..).symm, w802905,
    w538570 _ fun d => w166225 ((d.mul_right _).mul_left _), fun σ => ?_⟩
  obtain ⟨τ, hτ⟩ := w398963 σ
  obtain ⟨i₀, w674330, w399631⟩ := w475049 τ
  obtain ⟨π, hπ⟩ : ∃ π : ℂ, π = a - (τ⁻¹ * τ₀) θ := ⟨_, rfl⟩
  have p1 : π ∈ K := hπ ▸ sub_mem (intCast_mem _ a) (SetLike.coe_mem _)
  have p2 : IsIntegral ℤ π := hπ ▸ (isIntegral_intCast a).sub (w575353 _).1
  obtain ⟨ρ, w042049, w182631⟩ : ∃ ρ : ℂ, IsIntegral ℤ ρ ∧ ((f.eval a).natAbs : ℂ) = π * ρ := by
    obtain ⟨ρ, e⟩ := sub_dvd_eval_sub (a : integralClosure ℤ ℂ) ⟨_, (w575353 (τ⁻¹ * τ₀)).1⟩ (f.map (Int.castRingHom _))
    obtain ⟨u, hu⟩ := Int.dvd_natAbs.2 (dvd_refl (f.eval a))
    have z : eval (⟨_, (w575353 (τ⁻¹ * τ₀)).1⟩ : integralClosure ℤ ℂ) (f.map (Int.castRingHom _)) = 0 :=
      (eval_map_algebraMap f _).trans (Subtype.ext ((aeval_algHom_apply (integralClosure ℤ ℂ).val _ f).symm.trans (w575353 _).2))
    rw [eval_intCast_map, z, sub_zero] at e
    exact ⟨ρ * u, ρ.2.mul (isIntegral_intCast u), by
      rw [← Int.cast_natCast, hu, Int.cast_mul, ← mul_assoc, hπ]; exact congrArg (· * _) (congrArg Subtype.val e)⟩
  have w837908 : π ≠ 0 := left_ne_zero_of_mul (w182631 ▸ Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 a2))
  have w391106 : ∀ (σ' : ℂ ≃+* ℂ) (τ' : K ≃ₐ[ℚ] K), (∀ a : K, σ' a = τ' a) → σ' π = a - (τ' * (τ⁻¹ * τ₀)) θ := fun σ' τ' h => by
    rw [hπ, map_sub, map_intCast, h]; rfl
  have w597129 : w224615 K m₀ π ∧ w224615 K m₀ π⁻¹ := by
    have hh : ∀ σ' : ℂ ≃+* ℂ, 1 ≤ ‖σ' π‖ ∧ ‖σ' π‖ ≤ (2 * a.natAbs : ℕ) := fun σ' => (w398963 σ').elim fun τ' h => by
      rw [w391106 σ' τ' h]
      exact hs _ (w575353 _).2
    refine ⟨w224615.up ⟨p1, (w703345 _).mul p2, fun σ' => (hh σ').2⟩ (hm ▸ dvd_mul_left _ _) m0,
      w224615.up (D := (f.eval a).natAbs) ⟨inv_mem p1, by rwa [w182631, mul_right_comm, mul_inv_cancel₀ w837908, one_mul], fun σ' => ?_⟩
        (hm ▸ dvd_mul_right _ _) m0⟩
    rw [map_inv₀, norm_inv]
    exact (inv_le_one_of_one_le₀ (hh σ').1).trans (Nat.one_le_cast.2 (Int.natAbs_pos.2 a2))
  have cc' : ∀ a b (σ σ' : ℂ ≃+* ℂ), Commute ((v665522 D y a).map σ) ((v665522 D y b).map σ') := fun a b σ σ' =>
    (congrArg (Commute · _) (Matrix.ext fun i j => σ'.apply_symm_apply _)).mp
      ((w802578 b (w397731 c (σ.trans σ'.symm) a)).map σ'.mapMatrix)
  have w136914 := w566256 (cc' π π⁻¹) fun σ => (map_mul σ.mapMatrix _ _).symm.trans (by rw [(w205603 c.1 w837908).2, map_one])
  have w983981 : ∀ b, b = π ∨ b = π⁻¹ → ∃ g, (w802580 D ((m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length) g ∧
      ∀ i j, w224615 K ((m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length) (v083616 g i j)) ∧ v481252 D g y = y ∧
      v083616 g = (s.map fun σ : ℂ ≃+* ℂ => (v665522 D y b).map σ).prod ∧ ∀ H, H = ((s.eraseIdx i₀).map fun σ : ℂ ≃+* ℂ =>
        (v665522 D y b).map σ).prod → H ∈ v152324 _ O.toSubring ∧ v083616 g = (v665522 D y b).map σ * H := fun b hb => by
    have w419095 : ∀ P : ℂ → Prop, P π → P π⁻¹ → P b ∧ P b⁻¹ := fun P p q => by
      obtain rfl | rfl := hb
      exacts [⟨p, q⟩, ⟨q, (inv_inv π).symm ▸ p⟩]
    have w892533 := w419095 (· ∈ K) p1 (inv_mem p1)
    obtain ⟨g, g1, g2, w731638⟩ := w303567 b w892533.1 (w419095 (· ≠ 0) w837908 (inv_ne_zero w837908)).1
    have w826752 := w419095 (w224615 K m₀) w597129.1 w597129.2
    have m1 := w035946 (s.map fun σ : ℂ ≃+* ℂ => (v665522 D y b).map σ)
      (List.forall_mem_map.2 fun σ' _ i j => w683547 σ' (w198065 w826752.1 w826752.2 h2 m0 w966260 i j))
    rw [List.length_map, ← w731638] at m1
    refine ⟨g, ⟨⟨g1, fun i j => (w038871 (pow_pos q0 _) (m1 i j)).1⟩, m1⟩, g2, w731638,
      fun H e => ⟨e ▸ list_prod_mem (List.forall_mem_map.2 fun σ' m => ?_), ?_⟩⟩
    · obtain ⟨i, p, ne, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 m
      obtain ⟨τ', h'⟩ := w398963 s[i]
      have d : (τ₀ θ : ℂ) - (τ' * (τ⁻¹ * τ₀)) θ ≠ 0 := fun e => ne (congrArg Fin.val (w399631 ⟨i, p⟩ (by
        rwa [show τ = τ' from mul_right_cancel ((mul_inv_cancel_left τ τ₀).trans (t2 (sub_eq_zero.1 e)))])))
      have u : O.valuation (s[i] π) = 1 := by
        have u1 := (O.valuation_le_one_iff _).2 (io (.refl ℂ) _ (h3 τ₀ (τ' * (τ⁻¹ * τ₀))))
        have w780697 := ((O.valuation_le_one_iff _).2 (w179563 _ ((w575353 τ₀).1.sub (w575353 (τ' * (τ⁻¹ * τ₀))).1))).antisymm
          ((inv_le_one₀ (O.valuation.pos_iff.2 d)).1 ((map_inv₀ _ _).symm.trans_le u1))
        rw [w391106 _ _ h', ← sub_add_sub_cancel _ (τ₀ θ : ℂ), O.valuation.map_add_eq_of_lt_right (h0.trans_eq w780697.symm), w780697]
      have w := w419095 (· ∈ O.toSubring.comap s[i].toRingHom) ((O.valuation_le_one_iff _).1 u.le)
        ((O.valuation_le_one_iff _).1 ((congrArg _ (map_inv₀ s[i] π)).trans_le (by rw [map_inv₀, u, inv_one])))
      exact w867539.2 fun i j => (w867539.1 (w888170 w.1 w.2 (w603763 _).1 (w603763 _).2) i j :)
    · rw [v083616, w731638, e, ← (((List.getElem_cons_eraseIdx_perm i₀.2).map _).prod_eq' (List.pairwise_map.2
        (List.pairwise_of_forall (cc' b b)))), List.map_cons, List.prod_cons]
      exact congrArg (· * _) (Matrix.ext fun i j => (w674330 ⟨_, w867539.1 (w888170 (S := K.toSubring) w892533.1 w892533.2
        (w867539.2 fun i j => (w456038 i j).1) (w867539.2 fun i j => (w456038 i j).2)) i j⟩).trans (hτ _).symm)
  obtain ⟨g, g1, g2, w731638, w969539⟩ := w983981 π (.inl rfl)
  obtain ⟨g', f1, -, w207706, w816711⟩ := w983981 π⁻¹ (.inr rfl)
  obtain rfl : g⁻¹ = g' := inv_eq_right_inv (map_injective (Rat.cast_injective (α := ℂ)) (((map_mul
    (Rat.castHom ℂ).mapMatrix g g').trans ((congrArg₂ _ w731638 w207706).trans (w136914 s))).trans (map_one (Rat.castHom ℂ).mapMatrix).symm))
  refine ⟨g, ⟨g1.1, f1.1, fun t h => funext fun i => Rat.cast_injective (α := ℂ) (((Rat.castHom ℂ).map_mulVec g t i).trans
    (congrFun (?_ : v083616 g *ᵥ _ = Rat.castHom ℂ ∘ t) i))⟩, g2, g1.2, fun v u => w731638 ▸ w953181 q0 (w597129.1.up w293545 q0) (w597129.2.up w293545 q0) u s,
      w731638 ▸ Commute.list_prod_left _ _ (List.forall_mem_map.2 fun σ' _ => w397731 c σ' π), ?_, π, _, (w969539 _ rfl).1, _, (w816711 _ rfl).1, w837908, by
      rwa [w391106 σ τ hτ, mul_inv_cancel_left], w136914 _, (w969539 _ rfl).2.trans (Commute.list_prod_right _ _
        (List.forall_mem_map.2 fun σ' _ => cc' π π σ σ')).eq, (w816711 _ rfl).2, w867539.2 fun i j => (w867539.1 (w603763 σ).1 i j :),
          w867539.2 fun i j => (w867539.1 (w603763 σ).2 i j :)⟩
  · have z : v665522 D y π *ᵥ (Rat.castHom ℂ ∘ t) = Rat.castHom ℂ ∘ t := by
      rw [w208144 π (s := 0) (by
        rw [v926915, smul_mulVec, show Rat.castHom ℂ ∘ t = v337716 (w729349 t) from funext fun i => (ofReal_ratCast _).symm, w108612,
          ← w801708, h y c.1, zero_smul]
        exact funext fun _ => mul_zero _)]
      simp [v157470]
    rw [w731638]
    refine List.prod_induction (fun M => M *ᵥ _ = Rat.castHom ℂ ∘ t) (fun M M' p q => by rw [← mulVec_mulVec, q, p])
      (one_mulVec _) (List.forall_mem_map.2 fun σ _ => funext fun i => ?_)
    have := σ.toRingHom.map_mulVec (v665522 D y π) (Rat.castHom ℂ ∘ t) i
    rw [z, show σ.toRingHom ∘ Rat.castHom ℂ ∘ t = Rat.castHom ℂ ∘ t from funext fun j => map_ratCast σ _] at this
    exact this.symm.trans (map_ratCast σ _)
  · rw [w731638]
    generalize s = s'
    induction s' with
    | nil => exact (congrArg _ (map_one _)).mpr Module.End.isSemisimple_id
    | cons σ s' ih =>
      rw [List.map_cons, List.prod_cons, map_mul]
      exact .mul_of_commute ((Commute.list_prod_right _ _ (List.forall_mem_map.2 fun σ' _ => cc' π π σ σ')).map _)
        (w682580 c.1 π σ) ih

theorem w834959 (w109143 : w810138.F.w781405) (kf : w399838.w624951.w225665) (w844389 : w399838.w624951.w687109) : w399838.w624951.w033972 := fun D R y N₀ sd w093081 w314287 w018519 => by
  have w774495 := sd.1
  have c := w093081.1
  obtain ⟨⟨_, rk, -⟩, _, -, θ, t0, t1, t2⟩ := kf R w774495
  have w975244 : θ ∈ w399838.w624951.w871030 R := t2 ▸ IntermediateField.mem_adjoin_simple_self ℚ θ
  obtain ⟨c₀, c0, h⟩ := w940603 w109143 kf w844389 sd w093081 w314287 w018519 rk (IntermediateField.subset_adjoin _ _ (w563144 w774495))
    (fun i => IntermediateField.subset_adjoin _ _ (w399838.K.P.w174985 ofRealHom (w093081.2 (i, ())))) ⟨θ, w975244⟩
    (w399838.K.P.w661304 (algebraMap _ ℂ) t0) ((isIntegral_algebraMap_iff (B := ℂ)).1 t1) fun τ τ' e => AlgEquiv.coe_algHom_injective
      (IntermediateField.algHom_ext_of_eq_adjoin ℚ t2.symm fun x m => by obtain rfl := m; exact Subtype.ext e)
  obtain ⟨-, q, O, -, -, -, -, q0, w087246, -, -, h'⟩ := h 2 1 le_rfl one_pos (by norm_num)
  obtain ⟨α, g1, g2, w731638, -, w120277, s, π, H, h1, H', h2, w837908, p1 : O.valuation π < 1, i, e : _ = H * v665522 D y π, -⟩ := h' (.refl ℂ)
  have w105579 : q ≤ A 61 R := w087246.trans (w399838.w693945.w857491 w774495 (w220534 w774495 (by decide)) c0)
  have dg : ∀ v (μ : ℂ), v083616 α *ᵥ v = μ • v → ∀ σ : ℂ ≃+* ℂ, w205455 D y (σ ∘ v) := fun v μ b σ =>
    v451400 c.1 h1 h2 i e w120277 w837908 p1 (μ := σ μ) (funext fun j => by
      have := σ.toRingHom.map_mulVec (v083616 α) v j
      rw [b, show (v083616 α).map σ.toRingHom = v083616 α from Matrix.ext fun i j => map_ratCast σ _] at this
      exact this.symm.trans (map_mul σ _ _))
  refine ⟨α, ⟨q, up w105579, q0, g1⟩, fun i j => w399838.w060607.w758391 ((w038871 q0 (w731638 i j)).2 w774495 w105579) (w743159 (by decide)),
    ⟨g1.1.1, g2, s.iSup_eigenspace_eq_top, O, _, (one_lt_inv₀ (O.valuation.pos_iff.2 w837908)).2 p1, fun v μ v0 a b =>
      (w161593 h1 h2 i v0 (inv_ne_zero w837908) (by rw [← congrArg (v665522 D y π *ᵥ ·) a, mulVec_mulVec, (w399973 c.1 π).2.1, smul_mulVec, a])
        (e ▸ b)).trans (map_inv₀ _ _)⟩, c₀, up c0, fun Z N z n0 n1 => ?_⟩
  obtain ⟨l, q, O, a1, a2, a3, w560602, w531508, w142267, a7, w955566, h⟩ := h Z N z n0 n1
  refine ⟨l, q, O, a1, a2, a3, w560602, w531508, w142267, a7, w955566, fun σ => ?_⟩
  obtain ⟨g, g1, g2, -, w969539, -, -, π, H, h1, H', h2, -, p1, -, e1, e2, p, q⟩ := h σ
  have w942729 : ∀ (b : ℂ) (M : w427199 D.n ℂ), σ.mapMatrix (b • M) = σ b • σ.mapMatrix M := fun b M =>
    Matrix.ext fun i j => map_mul σ _ _
  have w456038 := congrArg σ.mapMatrix (w399973 c.1 π).1
  have w475049 := congrArg σ.mapMatrix (w399973 c.1 π⁻¹).2.2
  simp only [map_mul, map_add, map_sub, map_one, w942729, inv_inv] at w456038 w475049
  simp only [RingEquiv.mapMatrix_apply] at w456038 w475049
  refine ⟨g, g1, ⟨g2, fun v μ b => w969539 v (dg v μ b)⟩, fun i j => ⟨?_, ?_⟩⟩
  · rw [e1, mul_assoc, w456038, mul_smul_comm, Matrix.smul_apply, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (w867539.1 (mul_mem h1 p) i j))).trans_lt p1
  · rw [e2, ← mul_assoc, w475049]
    exact w867539.1 (mul_mem (add_mem (w105339 ((O.valuation_le_one_iff _).1 p1.le) q)
      (sub_mem (sub_mem (one_mem _) p) q)) h2) i j

end w581521.w624951.w562731
