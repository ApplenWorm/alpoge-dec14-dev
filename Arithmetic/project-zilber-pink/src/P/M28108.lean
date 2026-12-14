import P.M14075
import P.M76931
import P.M84104

set_option autoImplicit false
noncomputable section
namespace w581521.H.w243065
open Matrix w581521.L w581521.w234091.w674209 w399838.H.G
theorem w796275 (D : w063846) : w691029 D (((w825663 D.L ℤ).det.natAbs + 3) * D.n) := fun U V y N w121314 w018320 le id pf w807418 => by
  obtain ⟨v, w165243⟩ := w234091.w229290 w807418
  obtain ⟨M, w, w857491⟩ := w689488 w018320
  have M0 : (M : ℝ) ≠ 0 := (w234091.w006108.v918797 w857491).ne'
  have E : w071842 D (w398963 U) N (w283547 v) := ⟨w234091.w006108.v527400 w165243, fun a _ m => w234091.w006108.v638756 w165243 a m, w585499 w121314⟩
  have P0 : w071842 D (w398963 V) M (w283547 w) := ⟨w234091.w006108.v527400 w857491, fun a _ m => w234091.w006108.v638756 w857491 a m, w585499 w018320⟩
  have P : w071842 D (w398963 V) 1 ((M : ℝ)⁻¹ • w283547 w) := ⟨fun a => by rw [smul_mulVec]; exact Submodule.smul_mem _ _ (P0.mem a),
    fun a z m => by rw [smul_mulVec, smul_dotProduct, P0.w358304 a z m, smul_eq_mul, inv_mul_cancel_left₀ M0, one_mul], P0.nd⟩
  have w022064 : ∀ S : w427199 D.n ℤ, (w283547 S * ((M : ℝ)⁻¹ • w283547 w)).trace = ((M : ℚ)⁻¹ * (S * w).trace : ℚ) := fun S => by
    rw [mul_smul_comm, trace_smul, ← map_mul, smul_eq_mul, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_intCast]
    exact congrArg _ (w234091.w006108.w812610 _)
  generalize (M : ℝ)⁻¹ • w283547 w = p at P w022064
  replace id : ∀ x ∈ w398963 U, ∀ z ∈ w398963 V, ad D.L ℝ x *ᵥ z ∈ w398963 V := w359305 fun x a z b => w663332 (id x a z b)
  obtain ⟨G, hG⟩ : ∃ G : w427199 D.n ℝ, ∀ a b, a ⬝ᵥ G *ᵥ b = (ad D.L ℝ (w283547 v *ᵥ a) * ad D.L ℝ (w283547 v *ᵥ b) * p).trace :=
    ⟨toBilin'.symm (((LinearMap.mul ℝ _).compl₁₂ (w447472 D.L ℝ ∘ₗ (w283547 v).mulVecLin) (w447472 D.L ℝ ∘ₗ (w283547 v).mulVecLin)).compr₂
      (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ p)), fun a b => by
        rw [← toBilin'_apply', LinearEquiv.apply_symm_apply]; rfl⟩
  have gi : ∀ i j, ∃ g : ℤ, (g : ℝ) = G i j := fun i j => by
    have s : ∀ i, ad D.L ℝ (w283547 v *ᵥ Pi.single i 1) = w283547 (ad D.L ℤ (v *ᵥ Pi.single i 1)) := fun i => by
      rw [w158903]
      exact congrArg _ (funext fun j => by simp [w729349, w684624])
    have k := hG (Pi.single i 1) (Pi.single j 1)
    have c : p * (ad D.L ℝ (w283547 v *ᵥ Pi.single i 1) * ad D.L ℝ (w283547 v *ᵥ Pi.single j 1) * p) = _ * _ * p :=
      ext_iff_mulVec.2 fun a => by
        rw [← mulVec_mulVec a p, P.v062926, one_smul]
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact id _ (E.mem _) _ (id _ (E.mem _) _ (P.mem a))
    rw [s, s, ← map_mul] at c k
    rw [mulVec_single_one, single_one_dotProduct] at k
    exact (w810138.w107632.w936535 _ p _ c (w022064 _)).imp fun _ e => e.trans k.symm
  choose g hg using gi
  have w776711 : w283547 (w825663 D.L ℤ) = w825663 D.L ℝ := rfl
  obtain ⟨t1, t2, w823203, w748634⟩ := v537254 w121314 w018320 le id pf (T := w283547 ((w825663 D.L ℤ).adjugate * of g)) (d := (w825663 D.L ℤ).det)
    (w234091.w006108.v918797 w165243).ne' (((Int.castRingHom ℝ).map_det _).trans_ne (w084195 D.mem)) E P fun a b => by
      rw [mulVec_mulVec, ← w776711, ← map_mul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul, map_zsmul,
        show w283547 (of g) = G from Matrix.ext hg, smul_mulVec, dotProduct_smul, hG, zsmul_eq_mul]
  generalize (w825663 D.L ℤ).adjugate * of g = T, (w825663 D.L ℤ).det = d at t1 t2 w823203 w748634 ⊢
  have w583709 : (2 : ℝ) ≤ N + 2 := le_add_of_nonneg_left N.cast_nonneg
  obtain ⟨N', k, S, n0, n1, -, w570428⟩ := w810138.w107632.w242558 T ((N + 2) ^ (d.natAbs + 2)) (one_le_pow₀ (one_le_two.trans w583709))
    fun z hz => by
      obtain ⟨x, x0, hx⟩ := (w810138.w107632.w648953 _ z).1 hz
      obtain ⟨A, A', δ, e1, -, e2⟩ := w450089 (w396750 (connectedComponentIn_subset _ _ w121314.1)) w823203
      have w694113 := mul_eq_one_comm.1 e1
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (show Complex.ofRealHom.mapMatrix A' *ᵥ x ≠ 0 from fun e => x0 (by
        rw [← one_mulVec x, ← map_one Complex.ofRealHom.mapMatrix, ← e1, map_mul, ← mulVec_mulVec, e, mulVec_zero]))
      have w033666 := congrArg (fun x => (Complex.ofRealHom.mapMatrix A' *ᵥ x) i) hx
      simp only [show T.map (Int.castRingHom ℂ) = Complex.ofRealHom.mapMatrix (w283547 T) from
        Matrix.ext fun i j => (Complex.ofReal_intCast _).symm] at w033666
      rw [mulVec_mulVec, ← map_mul, e2, ← mul_assoc, ← mul_assoc, w694113, one_mul, map_mul, ← mulVec_mulVec, mulVec_smul,
        RingHom.mapMatrix_apply _ (diagonal δ), diagonal_map (map_zero _), mulVec_diagonal] at w033666
      rw [← mul_right_cancel₀ hi w033666, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, pow_add]
      refine (w748634 _ (A *ᵥ Pi.single i 1) (fun e => ?_) ?_).trans (mul_le_mul ?_ (by gcongr; linarith) (by positivity)
        (by positivity))
      · simpa [mulVec_mulVec, w694113, -mulVec_single] using congrArg (A' *ᵥ ·) e
      · rw [e2, mulVec_mulVec, mul_assoc, w694113, mul_one, ← mulVec_mulVec, ← mulVec_smul, diagonal_mulVec_single,
          ← Pi.single_smul, smul_eq_mul]
      · rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact (by exact_mod_cast Nat.lt_two_pow_self.le : _ ≤ (2 : ℝ) ^ d.natAbs).trans (by gcongr)
  have w874698 : ∀ k c, w283547 T ^ k *ᵥ c = 0 → p *ᵥ c = 0 := fun k => by
    induction k with
    | zero => exact fun c e => by rw [← one_mulVec c, ← pow_zero (w283547 T), e, mulVec_zero]
    | succ k ih => exact fun c e => t2 c (by rw [← t1, ← mulVec_mulVec, ih _ (by rw [mulVec_mulVec, ← pow_succ, e])])
  refine ⟨N', (Nat.cast_le (α := ℝ)).1 (n1.trans ?_), n0, fun a => ⟨(T * S) *ᵥ a, w619814.1 ?_, fun x m => ?_⟩⟩
  · rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_two, pow_mul, pow_succ' _ (d.natAbs + 2)]
    gcongr
  · rw [w418333, map_mul, ← t1, mul_assoc, ← mulVec_mulVec]
    exact P.mem _
  · have e := P.w358304 (w729349 (w684624 (((N' : ℤ) • (1 : w427199 D.n ℤ) - T * S) *ᵥ a))) _ (w663332 m)
    rw [w874698 k _ (by rw [w418333, mulVec_mulVec, ← map_pow, ← map_mul, w570428, map_zero, zero_mulVec]), zero_dotProduct, one_mul,
      v286093.w330584, sub_mulVec, smul_mulVec, one_mulVec] at e
    exact (congrArg (· ⬝ᵥ _) (funext fun i => by simp [w684624])).trans (Rat.cast_eq_zero.1 e.symm)
end w581521.H.w243065

namespace w581521.w399875.w497977
open Matrix Complex w581521.w063846 w581521.H Filter Topology Metric w399838.H w399838.H.G
open MvPolynomial (eval)
open w810138.w527224 (w488775 w175802 w615345 w095070 w628036 w953472 v074912 w965520 w617739 v968609 w046834 w619806 w385141 w228890 w799569 w829423)
theorem w900886 {n c₀ : ℕ} (hc₀ : w753260 n c₀) : let p := Fin n × Fin n
    w681210 n ((Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p) := by
  classical
  intro p G _ y A K B hA hy hB hb
  let u : w427199 n ℤ →+ (p → ℤ) := AddMonoidHom.mk' (fun z x => z x.1 x.2) fun _ _ => rfl
  let u' : (p → ℤ) →+ w427199 n ℤ := AddMonoidHom.mk' (fun z => Matrix.of fun a b => z (a, b)) fun _ _ => rfl
  have hu : ∀ z, u' (u z) = z := fun _ => rfl
  have hy' : w619806 fun γ => u (y γ) := by
    intro γ
    obtain ⟨M, hM⟩ := hy γ
    refine ⟨u.comp (M.comp u'), fun δ => ?_⟩
    simp only [AddMonoidHom.comp_apply, hu, hM, map_add, map_nsmul]
  obtain ⟨w, hw, hs⟩ := w810138.w527224.v585129 w810138.w527224.w560378 w810138.w527224.w403806 G p _ A K hA hy'
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => u (y (w j))) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    have := hb _ _ (hw j) a.1 a.2
    rwa [Int.norm_eq_abs] at this)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (w810138.w527224.w611250 K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  by_cases hF : ∀ γ, {j | φ (y (γ * w j)) = 0}.ncard ≤ Fintype.card p
  · exact Or.inr ⟨w, fun γ => (hF γ).trans (Nat.le_add_left _ _)⟩
  left
  obtain ⟨γ, hγ⟩ := not_forall.1 hF
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  obtain ⟨M, hM⟩ := hy γ
  intro δ
  haveI := Fact.mk hl
  let ψ : (p → ℤ) →+ w427199 n (ZMod l) := φ.comp ((AddMonoidHom.id _ + 4 • M).comp u')
  have hψ : ∀ ε, ψ (u (y ε)) = φ (y (γ * ε)) := fun ε => by
    rw [hM]
    rfl
  have h4 : ψ _ = 0 := (Submodule.span_le (p := LinearMap.ker ψ.toIntLinearMap)).2 (by
    rintro _ ⟨j, hj, rfl⟩
    exact (hψ _).trans (Set.mem_toFinset.1 (hsub hj) :)) (hΔ s (u (y (γ⁻¹ * δ))) (by rw [Set.image_image]; exact hs s hcard.ge _))
  rw [map_zsmul, hψ, mul_inv_cancel_left, natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod l)] at h4
  exact (smul_eq_zero.1 h4).resolve_left fun h => hN (((ZMod.natCast_eq_zero_iff _ _).1 h).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)))
theorem w254881 (D : w063846) : w676155 D (Module.finrank ℝ (w427199 D.n ℝ) + 2 * (Fintype.card (Fin D.n) + 2)) := by
  have hmul : ∀ γ δ : D.w499190 3, (γ * δ).1.1 = γ.1.1 * δ.1.1 := fun _ _ => rfl
  set N := Fintype.card (Fin D.n) with hN
  refine fun G _ σ σ' A y B hB hy hA hA' => ⟨?_, ?_⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : w488775 1 (1 : w427199 D.n ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* D.w499190 3, w681938 τ A B → ∀ k γ, v968609 A k γ →
        w488775 (B ^ ((N + 2) * k)) ((τ γ).1.1) ∧ w488775 (B ^ ((N + 2) * k)) ((τ γ)⁻¹.1.1) := by
      rintro τ hτ k _ ⟨L, hL, w569935, rfl⟩
      suffices h : w488775 (B ^ ((N + 2) * L.length)) ((τ L.prod).1.1) ∧ w488775 (B ^ ((N + 2) * L.length)) ((τ L.prod)⁻¹.1.1) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨w799569 h.1 this, w799569 h.2 this⟩
      clear hL
      induction L with
      | nil =>
        rw [List.prod_nil, map_one, _root_.inv_one, List.length_nil, mul_zero, pow_zero]
        exact ⟨h1, h1⟩
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => w569935 x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (w569935 δ List.mem_cons_self)
        have w911673 : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨w799569 (w228890 (w799569 h4 (le_self_pow₀ hB1 two_ne_zero)) h2) w911673,
          w799569 (w228890 h3 (w799569 h5 (le_self_pow₀ hB1 two_ne_zero))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ hA k γ hγ
    obtain ⟨-, h4⟩ := word σ' hA' k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (w427199 D.n ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨w799569 (w228890 (w228890 h2 hy) h4) ?_, fun _ e => Set.eq_of_mem_singleton e ▸ ⟨w799569 h2 h5, w799569 h3 h5⟩⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (w427199 D.n ℝ) * (k + 1))])
  set o : G → w427199 D.n ℤ := fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 with ho
  have tmul : ∀ a b : w427199 D.n ℤ, w678029 (a * b) = w678029 a * w678029 b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (w427199 D.n ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // v968609 A k γ} => w678029 (o γ))
  have w965897 : ∀ k m γ, k ≤ m → v968609 A k γ → v968609 A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := w829423 U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, w965897 _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have w424931 : ∀ a γ, w678029 (o (a * γ)) = w678029 ((σ a).1.1) * w678029 (o γ) * w678029 ((σ' a)⁻¹.1.1) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have w264725 : ∀ γ ∈ Submonoid.closure A, w678029 (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [w424931]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (w678029 ((σ' a)⁻¹.1.1))).comp
        (LinearMap.mulLeft ℝ (w678029 ((σ a).1.1))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, w424931 _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, w217862, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // v968609 A k γ} => w678029 (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => w965897 _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (w217862.symm.le (w264725 γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩
end w581521.w399875.w497977
