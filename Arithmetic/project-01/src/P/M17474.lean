import P.M71871
import P.M69345

set_option autoImplicit false
noncomputable section
namespace w810138.w645496
open Matrix Complex w230523
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev w293067 (N : ℕ) : v460876 g ℤ →+* v460876 g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem w205267 {N : ℕ} {A B : v460876 g ℤ} : w810138.w217070 N A B ↔ w293067 N A = w293067 N B := by
  rw [← Matrix.ext_iff]
  exact forall₂_congr fun i j => dvd_sub_comm.trans (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).symm

theorem w628060 {N N' : ℕ} {A B : v460876 g ℤ} (d : N ∣ N') (h : w810138.w217070 N' A B) : w810138.w217070 N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)

theorem w416358 (k : ℤ) (z : ℂ) : ex (k / z) = ex (1 / z) ^ k := by
  rw [ex, ex, ← exp_int_mul]
  congr 1
  ring

theorem w217820 (E : v460876 g ℤ) (N : ℕ) (a b : w613553 g → ℤ) :
    w221971 (v407895 E (v099498 N a) (v099498 N b) / 2) = ex (1 / (2 * N ^ 2 : ℕ)) ^ (a ⬝ᵥ E *ᵥ b) := by
  have : v407895 E (v099498 N a) (v099498 N b) = (a ⬝ᵥ E *ᵥ b : ℤ) / N ^ 2 := by
    simp only [v407895, v099498, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← w416358, this, w221971, ex]
  congr 2
  push_cast
  ring

theorem w540329 (E : v460876 g ℤ) (N : ℕ) (θ : (w613553 g → ℝ) → ℂ) : w062698 E (v099498 N 0) θ = θ := by
  ext p
  simp [w062698, show v099498 N (0 : w613553 g → ℤ) = 0 from funext fun i => by simp [v099498], v407895, w221971]

theorem w698239 (d : w514288) {τ : w300491 g} (h : τ ∈ w499241 g) (N : ℕ) (a : w613553 g → ℤ) :
    (w456816 τ fun i => (a i : ℚ) / N) = w309952 τ (v099498 N a) := by
  rw [← ((d g).2 τ h).2]
  congr 1
  ext i
  simp [v099498]

theorem w991726 (d : w514288) {τ : w300491 g} (h : τ ∈ w499241 g) (M : ℕ) (c : w529675 g M) :
    w814753 M τ c = w309952 τ (v099498 M fun i => (c i : ℕ)) := by
  rw [← w698239 d h, w814753]
  simp

theorem w731638 (w485162 : w814132) (w391106 : w573373) (d : w514288) : w792351 := by
  intro g σ τ u N mk w314287
  refine ⟨⟨?_, fun a b => ?_⟩, fun 𝔩 hl => ?_⟩
  · obtain ⟨κ, -, h⟩ := mk.val
    exact ⟨κ, 0, fun a => by rw [w540329, ← w698239 d mk.src, ← w698239 d mk.src, h N _ (by positivity) dvd_rfl]⟩
  · obtain ⟨k, h1, h2⟩ := mk.mul (2 * N ^ 2) (by positivity)
    obtain ⟨m, hm⟩ := w343131.1 h2
    have z := w922891 (n := 2 * N ^ 2) (by positivity)
    rw [w217820, w217820, map_zpow₀, h1, w416358, ← _root_.zpow_mul, ← vecMul_transpose (u _) a, ← dotProduct_mulVec,
      mulVec_mulVec, mulVec_mulVec, mul_neg, neg_mul, hm, neg_add, ← smul_neg, ← smul_neg, add_mulVec, smul_mulVec,
      smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, zpow_add₀ (z.ne_zero (by positivity)),
      smul_eq_mul, smul_eq_mul, _root_.zpow_mul _ (_ : ℕ), zpow_natCast, z.pow_eq_one, _root_.one_zpow, mul_one]
  · obtain ⟨w431854, t, w032096, fr, -, le, -⟩ := (w391106 g σ τ τ u mk).2 𝔩 hl.1
    obtain rfl : w431854 = 𝔩 := LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq
      (((w485162 g w431854 τ).2 t).2.2 𝔩 τ hl.1.1 (hl.2.2 ▸ fun x hx =>
        ⟨hx.1, Submodule.span_mono (Set.image_mono (le hl.2.1)) hx.2⟩)) fr)
    exact w032096 N w314287

theorem v321794 (base : w006228) (a1 : w496287) (w560602 : w347176) (d : w514288) (c2 : w817818) : w979360 := by
  intro g
  refine w188696 (w258983 (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨w258653, 𝒯, B⟩, a1⟩ τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast w922891 (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (w414807 hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), w416358] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : w810138.w217070 (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, w269957, h⟩ := mk.val
  replace h : ∀ c, σ (w814753 M τ c) = κ * w814753 M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [w540329] at p
    rw [w991726 d hk.1, w991726 d mk.tgt, ← w698239 d hk.1, h M _ (by positivity) dvd_rfl, w698239 d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := w343131.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, v040221, v040221, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, w744651⟩ := B.w344779 τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 w744651 c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * w814753 M τ c₀ / σ (w814753 M τ c₀), div_ne_zero (mul_ne_zero w269957 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [v455516, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have w545248 := (B.w602365 γ hγ).imp (w628060 (w258653.mul_left 2)) (w628060 (w258653.mul_left 2))
  have w485701 : 4 ∣ 2 * M ^ 2 := (w258653.pow two_ne_zero).mul_left 2
  have u4 := (w205267.1 (mk.w555095 4 _ (by positivity) w485701)).trans (w205267.1 (w628060 w485701 u1))
  refine ⟨_, (w560602 g).1 σ _ _ _ _ _ _ mk ((w560602 g).2 γ τ' mk.tgt w545248), ?_⟩
  simpa only [w205267, map_mul, u4, map_one, mul_one] using w545248

theorem v939934 {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] {U V x x' y y' ω : Matrix n n R} {k : ℤ}
    (hω : ω * ω = -1) (hk : Uᵀ * ω * U = k • ω) (hV : V * U = 1) (hx : U * x = x' * U) (hy : U * y = y' * U) :
    (x'ᵀ * ω * y' * ω).trace = (xᵀ * ω * y * ω).trace := by
  have hU := mul_eq_one_comm.1 hV
  obtain rfl : U * x * V = x' := by rw [hx, mul_assoc, hU, mul_one]
  obtain rfl : U * y * V = y' := by rw [hy, mul_assoc, hU, mul_one]
  have e1 : k • V = -(ω * (Uᵀ * ω)) := by
    rw [← mul_one (Uᵀ * ω), ← hU, ← mul_assoc _ U, hk, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hω, neg_one_mul,
      smul_neg, neg_neg]
  have e2 : k • V * (ω * Vᵀ) = ω := by
    rw [e1, neg_mul, mul_assoc, mul_assoc, ← mul_assoc ω ω, hω, neg_one_mul, mul_neg, ← transpose_mul, hV,
      transpose_one, mul_neg, mul_one, neg_neg]
  calc _ = (Vᵀ * (xᵀ * (Uᵀ * ω * U) * y * (V * ω))).trace := by simp only [transpose_mul, mul_assoc]
    _ = (xᵀ * ω * y * (k • V * (ω * Vᵀ))).trace := by
      rw [trace_mul_comm, hk]
      simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
    _ = _ := by rw [e2]

theorem w805287 {u u' : ℕ → v460876 g ℤ} (w555095 : ∀ N N', 0 < N' → N ∣ N' → w810138.w217070 N (u N) (u N'))
    (w136914 : ∀ N, 0 < N → w810138.w217070 N (u' N * u N) 1) {ψ : v460876 g ℤ} {φ : v460876 g ℚ} (h : w502244 u u (v886128 ψ) φ) :
    ∃ ψ', v886128 ψ' = φ ∧ ∀ N, 0 < N → w810138.w217070 N (u N * ψ) (ψ' * u N) := by
  obtain ⟨D, A, B, w109557, hA, hB, h⟩ := h
  obtain rfl : A = (D : ℤ) • ψ := w096662 (hA.trans (w693582 D ψ).symm)
  obtain ⟨m, rfl⟩ : ∃ m, B = (D : ℤ) • m := by
    have a := w205267.1 (h D w109557)
    have b := mul_eq_one_comm.1 ((map_mul _ _ _).symm.trans ((w205267.1 (w136914 D w109557)).trans (map_one _)))
    have c : w293067 D ((D : ℤ) • ψ) = w293067 D 0 := w205267.1 (w343131.2 ⟨ψ, (zero_add _).symm⟩)
    rw [map_mul, map_mul, c, map_zero, mul_zero] at a
    simpa using w343131.1 (w205267.2 (show w293067 D B = w293067 D 0 by
      rw [← mul_one (w293067 D B), ← b, ← mul_assoc, ← a, zero_mul, map_zero]))
  refine ⟨m, smul_right_injective _ (show (D : ℚ) ≠ 0 by positivity) ((w693582 D m).symm.trans hB), fun N w314287 => ?_⟩
  rw [w205267, map_mul, map_mul, w205267.1 (w555095 N (D * N) (by positivity) (dvd_mul_left _ _)), ← map_mul, ← map_mul,
    ← w205267]
  intro i j
  have := h (D * N) (by positivity) i j
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul] at this
  exact (mul_dvd_mul_iff_left (by positivity)).1 this

theorem w008415 (l1 : v804937) {τ : w300491 g} (h : τ ∈ w499241 g) {x : v460876 g ℤ} (c : w040329 τ * w343542 (w277309 x) = w343542 (w277309 x) * w040329 τ)
    (hx : x ≠ 0) : 0 < -(xᵀ * J _ ℤ * x * J _ ℤ).trace := by
  obtain ⟨sq, -, p, -⟩ := (l1 g).1 τ h
  have := w379283 p p.inv fun h : w343542 (w277309 x) = 0 => hx (w096662 (w148765 (h.trans (map_zero (w735801.comp w129769)).symm)))
  have iq : (w814766 τ)⁻¹ = -(w040329 τ * J _ ℝ) := inv_eq_right_inv (by
    rw [w814766, neg_mul_neg, mul_assoc, ← mul_assoc (w040329 τ), sq, neg_one_mul, mul_neg, J_squared, neg_neg])
  have w403562 : w343542 (w277309 (J (Fin g) ℤ)) = J _ ℝ := by
    ext (i | i) (j | j) <;> simp [w343542, w277309, J, one_apply] <;> split_ifs <;> simp
  rw [iq, w814766, mul_neg, mul_neg, neg_mul, neg_mul, neg_neg, mul_assoc _ _ (w343542 _), mul_assoc (J _ ℝ), c,
    mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (w040329 τ), sq, neg_one_mul, mul_neg, mul_neg, mul_neg, trace_neg, ← w403562,
    show (w343542 (w277309 x))ᵀ = w343542 (w277309 xᵀ) from rfl, ← w932100, ← w932100, ← w932100, ← w418333, ← w418333, ← w418333, w523011,
    w887630, ← mul_assoc, ← mul_assoc] at this
  exact_mod_cast this

theorem w967573 {a b : ℤ} (h : ∀ n : ℕ, 0 < n → (a : ZMod n) = b) : a = b :=
  (sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
    (h ((b - a).natAbs + 1) (by omega))) (by omega))).symm

theorem w135063 {n : ℕ} {k : ℤ} {u v x x' y y' : v460876 g ℤ} (hk : w810138.w217070 n (uᵀ * J _ ℤ * u) (k • J _ ℤ))
    (w573381 : w810138.w217070 n (v * u) 1) (hx : w810138.w217070 n (u * x) (x' * u)) (hy : w810138.w217070 n (u * y) (y' * u)) :
    (((x'ᵀ * J (Fin g) ℤ * y' * J (Fin g) ℤ).trace : ℤ) : ZMod n) = ((xᵀ * J (Fin g) ℤ * y * J (Fin g) ℤ).trace : ℤ) := by
  have t : ∀ x : v460876 g ℤ, ((x.trace : ℤ) : ZMod n) = (w293067 n x).trace := fun x =>
    AddMonoidHom.map_trace (Int.castRingHom (ZMod n)) x
  have r : ∀ x : v460876 g ℤ, w293067 n xᵀ = (w293067 n x)ᵀ := fun _ => rfl
  simp only [w205267, t, r, map_mul, map_zsmul, map_one] at hk w573381 hx hy ⊢
  exact v939934 (by rw [← map_mul, J_squared, map_neg, map_one]) hk w573381 hx hy

theorem v113116 (l1 : v804937) (a3 : w035968) (w085608 : w042989) : v511044 := by
  intro g σ τ u mk h4 N w314287 ψ hψ
  obtain ⟨⟨u', -, w136914⟩, a3⟩ := a3 g σ τ τ u mk
  let A : AddSubgroup (v460876 g ℤ) := ((Subring.centralizer {w040329 τ}).comap (w735801.comp w129769)).toAddSubgroup
  have hA : ∀ x, x ∈ A ↔ w040329 τ * w343542 (w277309 x) = w343542 (w277309 x) * w040329 τ := fun x => forall_eq
  clear_value A
  have : ∀ x : A, ∃ y : A, ∀ N, 0 < N → w810138.w217070 N (u N * x.1) (y.1 * u N) := fun x => by
    obtain ⟨φ, l, c⟩ := a3 _ ((hA x).1 x.2)
    obtain ⟨y, rfl, h⟩ := w805287 mk.w555095 w136914 l
    exact ⟨⟨y, (hA y).2 c⟩, h⟩
  choose ρ hρ using this
  let B : A →+ A →+ ℤ := .mk' (fun x => .mk' (fun y => -(x.1ᵀ * J _ ℤ * y.1 * J _ ℤ).trace) fun y z => by
    rw [AddSubgroup.coe_add, mul_add, add_mul, trace_add, neg_add]) fun x z => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, AddSubgroup.coe_add, transpose_add, add_mul,
        trace_add, neg_add]
  have := w085608 A B ρ (fun x y => congrArg Neg.neg ?_) (fun x hx => ?_) (fun x y => congrArg Neg.neg ?_) (fun x => ?_)
    ⟨ψ, (hA ψ).2 (by simpa using hψ)⟩
  · have e := hρ ⟨ψ, (hA ψ).2 (by simpa using hψ)⟩ N w314287
    rwa [this] at e
  · rw [← trace_transpose, transpose_mul, trace_mul_comm]
    simp [mul_assoc]
  · exact w008415 l1 mk.src ((hA _).1 x.2) fun h => hx (Subtype.ext h)
  · refine w967573 fun n n0 => ?_
    obtain ⟨k, -, hk⟩ := mk.mul n n0
    exact w135063 hk (w136914 n n0) (hρ x n n0) (hρ y n n0)
  · obtain ⟨m, hm⟩ := w343131.1 (w205267.2 (show w293067 4 (ρ x).1 = w293067 4 x.1 by
      have := w205267.1 (hρ x 4 (by omega))
      obtain h | h := h4 <;> simpa only [map_mul, w205267.1 h, map_neg, map_one, one_mul, mul_one, neg_mul, mul_neg,
        neg_inj] using this.symm))
    have e : (ρ x - x).1 = 4 • m := (sub_eq_iff_eq_add'.2 hm).trans (natCast_zsmul m 4)
    refine ⟨⟨m, (hA m).2 ?_⟩, Subtype.ext e⟩
    have := (hA _).1 (ρ x - x).2
    rw [e, show w343542 (w277309 (4 • m)) = 4 • w343542 (w277309 m) from map_nsmul (w735801.comp w129769) 4 m, ← Nat.cast_smul_eq_nsmul ℝ,
      mul_smul_comm, smul_mul_assoc] at this
    exact smul_right_injective _ (by simp) this

end w810138.w645496
