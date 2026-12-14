import P.M34855
import P.M22477
import P.M09923
import P.M78800
import P.M44371
import P.M85187
import P.M57825
import P.M78394
import P.M35889

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.w497977
open Matrix Complex w581521.w063846 w581521.H Filter Topology Metric
open MvPolynomial (eval)
open w810138.w527224 (w488775 w175802 w615345 w095070 w628036 w953472 v074912 w965520 w617739 v968609 w046834 w619806 w385141 w228890 w799569 w829423)
open w810138.w468798 (v017302)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)

theorem w474483 : w747509 := fun κ _ _ T C c h4 h => by
  have hb : ∀ n : ℕ, w488775 (|C| * (n + 1) ^ c) (T ^ n) := fun n => w799569 (h n)
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have C0 := abs_nonneg C
  generalize |C| = C at hb C0
  constructor
  · have d : ∀ k j : ℕ, w488775 (2 ^ k * (C * (j + k + 1) ^ c)) ((T - 1) ^ k * T ^ j) := fun k => by
      induction k with
      | zero => simpa using hb
      | succ k ih =>
        intro j a b
        rw [pow_succ (T - 1), mul_assoc, sub_one_mul, ← pow_succ', mul_sub, Matrix.sub_apply, pow_succ' (2 : ℝ), mul_assoc (2 : ℝ),
          two_mul]
        refine (norm_sub_le _ _).trans (add_le_add ((ih _ a b).trans_eq (by push_cast; ring)) ((ih _ a b).trans ?_))
        gcongr
        exact k.le_succ
    obtain ⟨k, hk⟩ := (((((tendsto_pow_const_div_const_pow_of_one_lt c one_lt_two).const_mul C).comp
      (tendsto_add_atTop_nat 1)).eventually_lt_const (by rw [mul_zero]; exact one_half_pos))).exists
    choose A hA using h4
    have e : T - 1 = (4 : ℤ) • of A := Matrix.ext hA
    refine ⟨k, Matrix.ext fun a b => ?_⟩
    have := d k 0 a b
    rw [pow_zero, mul_one] at this
    rw [e, smul_pow, Matrix.smul_apply, smul_eq_mul] at this ⊢
    refine mul_eq_zero_of_right _ (Int.abs_lt_one_iff.1 (Int.cast_lt.1 (lt_of_mul_lt_mul_left (a := (2 : ℝ) ^ k * 2 ^ k) ?_
      (by positivity))))
    rw [norm_mul, norm_pow, Int.norm_eq_abs, Int.norm_eq_abs, show |((4 : ℤ) : ℝ)| = 2 * 2 by norm_num, mul_pow] at this
    rw [Function.comp_apply, ← mul_div_assoc, div_lt_iff₀ (by positivity), pow_succ (2 : ℝ)] at hk
    push_cast at this hk ⊢
    rw [zero_add] at this
    exact this.trans_lt (by rw [mul_one]; exact mul_lt_mul_of_pos_left (by linarith) (by positivity))
  · rintro rfl
    simp only [pow_zero, mul_one] at hb
    have e := w810138.w527224.w463453 _ (w810138.w527224.w317477 κ T C h4 fun n => w799569 (hb n) (le_mul_of_one_le_right C0 (by simp)))
    obtain ⟨n, hn⟩ := exists_nat_gt (C + C)
    refine sub_eq_zero.1 (Matrix.ext fun a b => Int.abs_lt_one_iff.1 (Int.cast_lt.1 (lt_of_mul_lt_mul_left (a := (n : ℝ)) ?_
      n.cast_nonneg)))
    have := (norm_sub_le _ _).trans (add_le_add (hb n a b) (hb 0 a b))
    rw [add_sub_cancel] at e
    rw [← Matrix.sub_apply, e, pow_zero, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul, norm_mul, Int.norm_natCast,
      Int.norm_eq_abs] at this
    push_cast
    linarith

theorem v424036 : v508713 := by
  classical
  intro n
  let p := Fin n × Fin n
  obtain ⟨c₀, hc₀⟩ := w810138.w527224.v376252 p
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, fun G _ y A K B hA hy hB hb => ?_⟩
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

theorem w395834 : w864606 := by
  intro D
  have hmul : ∀ γ δ : D.w499190 3, (γ * δ).1.1 = γ.1.1 * δ.1.1 := fun _ _ => rfl
  set N := Fintype.card (Fin D.n) with hN
  refine ⟨Module.finrank ℝ (w427199 D.n ℝ) + 2 * (N + 2), fun G _ σ σ' A y B hB hy hA hA' => ⟨?_, ?_⟩⟩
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
