import P.M87340
import P.M77392
import P.M52583
import P.M84421
import P.M79904

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w561525.w099478
open w581521 w399838.K Matrix Filter Topology
variable {D : w063846} {R : ℕ}
theorem w361913 : {p : w427199 D.n ℂ | p * p = p ∧ ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x}.Countable := by
  have : SecondCountableTopology (w427199 D.n ℂ) := inferInstanceAs (SecondCountableTopology (Fin D.n → Fin D.n → ℂ))
  have := (discreteTopology_subtype_iff (S := {p : w427199 D.n ℂ | p * p = p ∧ ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x})).2 fun p ⟨a, b⟩ => by
    have k : Continuous fun x : w427199 D.n ℂ => (1 - (x - p) * (x - p)).det :=
      (continuous_const.sub ((continuous_id.sub continuous_const).matrix_mul (continuous_id.sub continuous_const))).matrix_det
    refine inf_principal_eq_bot.2 (eventually_nhdsWithin_iff.2 (((k.continuousAt (x := p)).eventually_ne (y := 0) (by simp)).mono
      fun x n m ⟨a', b'⟩ => m (sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 n.isUnit).mul_left_eq_zero.1 ?_))))
    have c : p * x = x * p := w240050.w620167.w823596.v473848 b b'
    have e1 : x * (x * p) = x * p := by rw [← mul_assoc, a']
    have e2 : p * (x * p) = x * p := by rw [← c, ← mul_assoc, a]
    simp only [mul_sub, sub_mul, mul_one, a, a', c, e1, e2]
    abel
  exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
theorem w186640 (h : w224615 D R) {p : w427199 D.n ℂ} (a : p * p = p) (b : ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x) (i j) : w123946 (A 4 R) (p i j) := by
  have : w812906 (w407511 h.1) D.L 0 := ⟨h.2.1⟩
  have d : w671894 (A 1 R) fun q : Unit × w427199 D.n ℂ => q.2 * q.2 = q.2 ∧ ∀ x, ad D.L ℂ x * q.2 = q.2 * ad D.L ℂ x := w078961 h.1
  have c : v811181 ℂ (w427199 D.n ℂ) ≤ A 1 R := w294069 h.1 _
  have r : w816339 ℂ (A 2 (A 1 R)) () p := ((v783589.w180934 Unit _ _ ((w975141 h.1).w774495 1) (Nat.zero_le _) c _ d () () p ⟨a, b⟩).2 w361913).1
  rw [w541192] at r
  have t : w436018 ℂ (A 1 (A 3 R)) p := v783589.w761550.1 Unit _ _ ((w975141 h.1).w774495 3) (Nat.zero_le _) (c.trans (w599283 (by omega) R)) _ _ (·.elim) r
  rw [w541192] at t
  exact t (i, j, ())
theorem w595935 (h : w224615 D R) {k : Type} [Field k] (f : k →+* ℂ) {p : w427199 D.n k} (c : w240050.w172291.w823596 p) (i j) : w123946 (A 4 R) (p i j) :=
  P.w661304 f (w186640 h (c.map f).id (fun x => ((c.map f).r x).trans ((c.map f).l x).symm) i j)
theorem w848668 (w720830 : w240050.w348088) : w597527 (A 20) := fun _ R _ h e i j => w203318 (w595935 h Complex.ofRealHom (w240050.w925456.v276023 w720830 e) i j) (w599283 (by omega) R)

theorem rel {ι τ : Type} [Fintype ι] (b : w524132 R) (l : Fintype.card (Option ι) ≤ R) (w : Option ι → τ → ℚ) (hw : ∀ o t, w123946 R (w o t))
    {c : ι → ℚ} (e : ∀ t, ∑ j, c j * w (some j) t = w none t) :
    ∃ c : ι → ℚ, (∀ t, ∑ j, c j * w (some j) t = w none t) ∧ ∀ j, ∃ z : ℤ, ((A 1 R).factorial : ℚ) * c j = z := by
  have u : ∀ x : Option ι → ℚ, (∀ l ∈ Set.range fun t o => (w o t : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔
      ∀ t, w none t * x none + ∑ j, w (some j) t * x (some j) = 0 := fun x => Set.forall_mem_range.trans (forall_congr' fun t => by
    rw [dotProduct, Fintype.sum_option]; norm_cast)
  obtain ⟨x, ⟨x1, w838305⟩, w862646⟩ := (v783589.w153067 (Option ι) R (Set.range fun t o => (w o t : ℂ)) b l (by
    rintro _ ⟨t, rfl⟩ o; exact P.w174985 (Rat.castHom ℂ) (hw o.1 t))).2 (.X none) (by
      rw [MvPolynomial.totalDegree_X]; exact le_trans (by norm_num) b) ⟨fun o => o.elim (-1) c, (u _).2 fun t => by
        simp only [Option.elim, mul_comm (w _ t), e]; ring, by simp⟩
  rw [MvPolynomial.eval_X, Rat.cast_ne_zero] at w862646
  choose y hy using fun o => (⟨_, (Rat.den_eq_one_iff _).1 (w838305 o).1⟩ : ∃ z : ℤ, (z : ℚ) = x o)
  refine ⟨fun j => -x (some j) / x none, fun t => ?_, fun j => ?_⟩
  · refine mul_right_cancel₀ w862646 ?_
    rw [eq_neg_of_add_eq_zero_left ((u x).1 x1 t), Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  · have a := (w838305 none).2
    rw [← hy] at a w862646
    have a' : |y none| ≤ A 1 R := by exact_mod_cast a
    obtain ⟨q, hq⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (Int.cast_ne_zero.1 w862646))
      (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le a'))))
    refine ⟨-(q * y (some j)), ?_⟩
    show _ * (-x (some j) / x none) = _
    rw [← Int.cast_natCast, hq, ← hy none, ← hy (some j)]
    push_cast
    field_simp
theorem w674300 {n b : ℕ} {Γ : Subgroup (w473129 n)} (nb : n ≤ b) (w277002 : 1 ≤ b) (gen : Γ ≤ Subgroup.closure {γ ∈ Γ | w421579 b γ}) :
    Submodule.span ℚ ((fun γ => w430843 γ - 1) '' (Γ : Set (w473129 n))) ≤
      Submodule.span ℚ ((fun γ => w430843 γ - 1) '' {γ ∈ Γ | ∀ i j, |γ.1 i j| ≤ ((b * b) ^ (n * n + 1) : ℕ)}) := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Submodule ℚ (w427199 n ℚ), ∀ k, W k =
    Submodule.span ℚ ((fun γ => w430843 γ - 1) '' {γ ∈ Γ | ∀ i j, |γ.1 i j| ≤ ((b * b) ^ (k + 1) : ℕ)}) := ⟨_, fun _ => rfl⟩
  have w097175 : Monotone W := fun k l q => by
    rw [hW, hW]
    exact Submodule.span_mono (Set.image_mono fun γ m => ⟨m.1, fun i j => (m.2 i j).trans
      (Int.ofNat_le.2 (Nat.pow_le_pow_right (Nat.mul_pos w277002 w277002) (Nat.succ_le_succ q)))⟩)
  obtain ⟨k, w456038, w475049⟩ : ∃ k ≤ n * n, W (k + 1) ≤ W k := by_contra fun z => by
    have a : ∀ k ≤ n * n + 1, k ≤ Module.finrank ℚ (W k) := fun k => k.rec (fun _ => Nat.zero_le _) fun k ih l =>
      (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (w097175 k.le_succ) fun q => z ⟨k, by omega, q⟩))
    have := (a _ le_rfl).trans (Submodule.finrank_le _)
    simp [Module.finrank_matrix] at this
  have st : ∀ s ∈ Γ, (∀ i j, |s.1 i j| ≤ b) → ∀ γ, w430843 γ - 1 ∈ W k → w430843 (s * γ) - 1 ∈ W k := fun s m q γ x => by
    have s1 : w430843 s - 1 ∈ W k := w097175 k.zero_le (by
      rw [hW]
      exact Submodule.subset_span ⟨s, ⟨m, fun i j => (q i j).trans (Int.ofNat_le.2 (by simpa using Nat.le_mul_self b))⟩, rfl⟩)
    have id : ∀ γ, w430843 (s * γ) - 1 = w430843 s * (w430843 γ - 1) + (w430843 s - 1) := fun γ => by
      rw [show w430843 (s * γ) = w430843 s * w430843 γ from L.w283727 _ _, mul_sub, mul_one, sub_add_sub_cancel]
    have : W k ≤ (W k).comap (LinearMap.mulLeft ℚ (w430843 s)) := (hW k).trans_le (Submodule.span_le.2 (by
      rintro _ ⟨δ, ⟨d1, d2⟩, rfl⟩
      refine (Submodule.add_mem_iff_left _ s1).1 ((id δ).subst (motive := (· ∈ W k)) (w475049 ?_))
      rw [hW]
      refine Submodule.subset_span ⟨s * δ, ⟨mul_mem m d1, fun i j => ?_⟩, rfl⟩
      rw [Units.val_mul, mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le
        (mul_le_mul (q i l) (d2 l j) (abs_nonneg _) (Nat.cast_nonneg _))).trans ?_)
      rw [Finset.card_fin, nsmul_eq_mul, pow_succ' (b * b) (k + 1), ← mul_assoc]
      exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ nb)))
    rw [id]
    exact add_mem (this x) s1
  rw [← hW]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, m, rfl⟩
  refine w097175 w456038 (Subgroup.closure_induction_left (p := fun γ _ => w430843 γ - 1 ∈ W k) ?_ (fun s a γ _ => st s a.1 (fun i j => (a.2 i j).1) γ)
    (fun s a γ _ => st _ (inv_mem a.1) (fun i j => (a.2 i j).2) γ) (gen m))
  rw [show w430843 (1 : w473129 n) = 1 from L.w533388, sub_self]
  exact zero_mem _
open w240050 in
theorem w249577 (w924829 : F.w311857) (w236842 : w980100.w912355) (f670928 : w612598) (w720830 : w348088) (el : w159209) (fx : w719271) (w731930 : w523965) (w485162 : F.w814132) (w059456 : F.w406020)
    (h : w224615 D R) (gen : w317122 D 3 R) {e} (he : w705121 D e) : ∃ N₀, 0 < N₀ ∧ N₀ ≤ A 7 R ∧ w524098.w857949.w213651 D e N₀ := by
  obtain ⟨V, t, s, sp⟩ := w236842 D 3 three_pos dvd_rfl
  obtain ⟨π, p, w510753⟩ := w524098.v424999 w924829 f670928 w720830 he t s
  have r1 : 1 ≤ R := le_trans (by norm_num) h.1
  obtain ⟨g, g1, g2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    ((fun γ => w430843 γ - 1) '' {γ ∈ D.w499190 3 | ∀ i j, |γ.1 i j| ≤ ((R * R) ^ (D.n * D.n + 1) : ℕ)})
  have w609610 := fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2.ge (w674300 h.2.1.1 r1 gen.1 (sp _ (w510753 (Pi.single i 1)))))
  have w222759 := (Submodule.finrank_le (Submodule.span ℚ ((fun γ => w430843 γ - 1) '' {γ ∈ D.w499190 3 | ∀ i j, |γ.1 i j| ≤
    ((R * R) ^ (D.n * D.n + 1) : ℕ)}))).trans_eq (show _ = D.n * D.n by simp [Module.finrank_matrix])
  choose γ w674276 w780643 using g1
  have : w812906 (w407511 h.1) D.L 0 := ⟨h.2.1⟩
  have n1 : D.n * D.n + 1 ≤ A 1 R := w294069 h.1 _
  have w570428 : (R * R) ^ (D.n * D.n + 1) ≤ A 1 R := w294069 h.1 _
  have w074350 : w123946 (A 1 R) (w825663 D.L ℂ).det := w203318 (K.v015092 (K := ℂ) (w407511 h.1) 99 (b := (w825663 D.L ℂ).det) (by decide) ()) (w102175 h.1 99)
  have w833574 : ∀ (S : Type) [CommRing S], (w825663 D.L S).det = ((w825663 D.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (w825663 D.L ℤ)).symm
  have w809400 := ((v783589.w085240 _ _ w074350).2.2.2.2.2.2 ((w825663 D.L ℤ).det : ℤ) ((w833574 ℂ).trans (Rat.cast_intCast _).symm)).2
  rw [Rat.num_intCast] at w809400
  have w810668 : w524132 (A 4 R) := (w975141 h.1).w774495 4
  have w888237 : ∀ i a b, w123946 (A 5 R) (ad D.L ℚ (π *ᵥ Pi.single i 1) a b) := fun i a b => by
    have : w812906 (w407511 w810668) D.L 0 := ⟨(w892406 h (w214441 4 R)).2.1⟩
    have : w779472 ℚ (w407511 w810668) π 0 := .v728589 (w595935 h (Rat.castHom ℂ) p.ce)
    exact w203318 (K.v015092 (K := ℚ) (w407511 w810668) 99 (b := ad D.L ℚ (π *ᵥ Pi.single i 1)) (by decide) (a, b, ())) ((w102175 w810668 99).trans_eq (w541192 1 4 R))
  have w539055 : ∀ j a b, w123946 (A 5 R) (g j a b) := fun j a b => by
    have w747348 : w524132 (A 1 R) := (w975141 h.1).w774495 1
    have : ∀ x y, w219439 (w407511 w747348) ((γ j).1 x y).natAbs 0 := fun x y => .v146156 (((w674276 j).2 x y).trans (Int.ofNat_le.2 w570428))
    have : w219439 (w407511 w747348) D.n 0 := ⟨h.2.1.1.trans (w214441 1 R)⟩
    rw [← w780643]
    exact w203318 (K.v015092 (K := ℚ) (w407511 w747348) 99 (b := ((γ j).1.map (Int.cast : ℤ → ℚ) - 1 : w427199 D.n ℚ)) (by decide) (a, b, ()))
      (((w102175 w747348 99).trans_eq (w541192 1 1 R)).trans (w599283 (by omega) R))
  have k : ∀ i, ∃ c : _ → ℚ, ∑ j, c j • g j = ad D.L ℚ (π *ᵥ Pi.single i 1) ∧ ∀ j, ∃ z : ℤ, ((A 6 R).factorial : ℚ) * c j = z := fun i => by
    obtain ⟨c, hc⟩ := w609610 i
    obtain ⟨c', c1, c2⟩ := rel (R := A 5 R) ((w975141 h.1).w774495 5) (by
      rw [Fintype.card_option, Fintype.card_fin]; exact (Nat.succ_le_succ w222759).trans (n1.trans (w599283 (by omega) R)))
      (fun o (t : Fin D.n × Fin D.n) => o.elim (ad D.L ℚ (π *ᵥ Pi.single i 1)) g t.1 t.2) (fun o t => o.rec (w888237 i _ _) fun j => w539055 j _ _)
      (c := c) fun t => (Matrix.sum_apply _ _ _ fun j => c j • g j).symm.trans (congrFun₂ hc t.1 t.2)
    rw [w541192] at c2
    exact ⟨c', Matrix.ext fun a b => (Matrix.sum_apply _ _ _ _).trans (c1 (a, b)), c2⟩
  choose c c1 z c2 using k
  have d0 : (w825663 D.L ℚ).det ≠ 0 := L.w084195 D.mem
  have w314287 : 0 < (A 6 R).factorial * ((w825663 D.L ℤ).det.natAbs * (w825663 D.L ℤ).det.natAbs) :=
    Nat.mul_pos (Nat.factorial_pos _) (mul_self_pos.2 (Int.natAbs_ne_zero.2 (Int.cast_ne_zero.1 (w833574 ℚ ▸ d0))))
  refine ⟨_, w314287, ?_, w524098.w857949.w761176 f670928 w720830 el fx w731930 w485162 w059456 t s p w510753 (g := fun _ => g) (γ := fun _ => γ) c1 (fun _ j => (w674276 j).1)
    (fun _ => w780643) w314287 (C := fun i j => (z i j * (w825663 D.L ℤ).det) • (w825663 D.L ℤ).adjugate) fun i j => ?_⟩
  · have w355749 : w524132 (A 6 R) := (w975141 h.1).w774495 6
    have : w219439 (w407511 w355749) (w825663 D.L ℤ).det.natAbs 0 := .v146156 (w809400.trans (Int.ofNat_le.2 (w599283 (j := 1) (k := 6) (by omega) R)))
    exact (w294069 w355749 _).trans_eq (w541192 1 6 R)
  · rw [map_zsmul, RingHom.map_adjugate, show (Int.castRingHom ℚ).mapMatrix (w825663 D.L ℤ) = w825663 D.L ℚ from rfl, inv_def, Ring.inverse_eq_inv',
      smul_smul, ← Int.cast_smul_eq_zsmul ℚ, Nat.cast_mul, ← Int.cast_natCast (_ * _), Int.natAbs_mul_self, Int.cast_mul, Int.cast_mul,
      ← c2, ← w833574 ℚ]
    congr 1
    field_simp

end w399838.w561525.w099478
