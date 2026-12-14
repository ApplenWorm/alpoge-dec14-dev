import P.M44693
import P.M69830
import P.M41291
import P.M72960

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace w581521.w209888.w543396
open Matrix w581521.L w581521.w234091 w581521.w234091.w475849 w581521.w234091.w006108
open w692049 (w962158)
open W (w039537 v200799)
open w240050.w769822 (w930330)
variable {D : w063846} {U V : w508236 D.n} {x y : w295602 D.n ℝ} {t : w295602 D.n ℚ} {γ : w473129 D.n} {δ : w427199 D.n ℚ} {M N d : ℕ} {f g : ℕ → ℕ}

def v505362 (f : ℕ → ℕ) : Prop := ∃ p : Polynomial ℕ, ∀ T, f T = p.eval T
theorem v505362.v011996 : v505362 fun T => T := ⟨.X, fun _ => Polynomial.eval_X.symm⟩
theorem v505362.w220534 (a : ℕ) : v505362 fun _ => a := ⟨.C a, fun _ => Polynomial.eval_C.symm⟩
theorem v505362.add (a : v505362 f) (b : v505362 g) : v505362 fun T => f T + g T := by
  exact a.elim fun p a => b.elim fun q b => ⟨p + q, fun T => by rw [Polynomial.eval_add, ← a, ← b]⟩
theorem v505362.mul (a : v505362 f) (b : v505362 g) : v505362 fun T => f T * g T := by
  exact a.elim fun p a => b.elim fun q b => ⟨p * q, fun T => by rw [Polynomial.eval_mul, ← a, ← b]⟩
theorem v505362.pow (a : v505362 f) (k : ℕ) : v505362 fun T => f T ^ k := by
  exact a.elim fun p a => ⟨p ^ k, fun T => by rw [Polynomial.eval_pow, ← a]⟩
theorem v505362.le (a : v505362 f) : ∃ c : ℕ, ∀ (T : ℕ) (s : ℝ), 0 ≤ s → T ≤ s + 1 → f T ≤ (s + 2) ^ c := by
  obtain ⟨p, a⟩ := a
  obtain ⟨c, h⟩ := v024928 p
  refine ⟨2 * c, fun T s s0 l => (Nat.cast_le.2 (a T ▸ h T)).trans ?_⟩
  rw [pow_mul, Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; nlinarith) c

theorem w914503 : D.w457948 U x ≤ D.n := by
  exact (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem w366866 (h : D.Hom D δ) (d : w962158 N δ) : D.v463352 D δ := by
  exact ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.2.1.isUnit)).trans (Fintype.card_fin _), rfl, h⟩
theorem w126926 (h : ∀ b, ad D.L ℚ t *ᵥ b = 0 → δ *ᵥ b = b) (k : w776185 D x t) : w039537 δ x = x := by
  exact (w934931 (W := LinearMap.eqLocus (w343542 δ).mulVecLin .id)).2 (fun b m => (w506176 δ b).trans (congrArg w729349 (h b m)))
    (w240050.w769822.v569334.2 x k)
theorem w078532 (δ : w427199 D.n ℚ) : w926680.w871141 δ = (w343542 δ).map Complex.ofReal := by
  exact Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm
theorem w358394 (cn : w964983.w731612) (lv : F.w249175) (h : D.v463352 D δ) (d : w962158 N δ) (g : γ ∈ D.w499190 (3 * N ^ 2)) :
    ∃ γ' ∈ D.w499190 3, w692049.w277309 γ'.1 * δ = δ * w692049.w277309 γ.1 := by
  obtain ⟨-, d0, A, B, a, b⟩ := d
  have u := mul_nonsing_inv δ d0.isUnit
  have u' := nonsing_inv_mul δ d0.isUnit
  have k : ∀ β ∈ D.w499190 (3 * N ^ 2), ∃ T : w427199 D.n ℤ, w217210 3 T 1 ∧ (Int.castRingHom ℚ).mapMatrix T = δ * w656176 ℚ β * δ⁻¹ := fun β m => by
    choose S s using (((lv D _).1 β).1 m).2
    have e : w656176 ℚ β = 1 + (3 * N ^ 2 : ℚ) • (Int.castRingHom ℚ).mapMatrix (of S) := Matrix.ext fun i j => by
      simpa [sub_eq_iff_eq_add', one_apply] using congrArg (Int.cast : ℤ → ℚ) (s i j)
    refine ⟨1 + 3 • (A * of S * B), fun i j => ⟨(A * of S * B) i j, by
      rw [add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]⟩, ?_⟩
    rw [map_add, map_one, map_nsmul, map_mul, map_mul, show (Int.castRingHom ℚ).mapMatrix A = _ from a,
      show (Int.castRingHom ℚ).mapMatrix B = _ from b, e, mul_add, add_mul, mul_one, u]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨T, c, e⟩ := k γ g
  obtain ⟨T', -, e'⟩ := k _ (inv_mem g)
  have i : T * T' = 1 := map_injective (Int.castRingHom ℚ).injective_int (show (Int.castRingHom ℚ).mapMatrix _ =
    (Int.castRingHom ℚ).mapMatrix _ by
      rw [map_mul, map_one, e, e']
      linear_combination (norm := noncomm_ring) δ * w656176 ℚ γ * u' * w656176 ℚ γ⁻¹ * δ⁻¹ + δ * (w619373 (R := ℚ) γ).1 * δ⁻¹ + u)
  refine ⟨⟨T, T', i, mul_eq_one_comm.1 i⟩, ((lv D 3).1 _).2 ⟨w240050.K.w329596 cn ?_, c⟩, (congrArg (· * δ) e).trans (by
    rw [mul_assoc, u', mul_one]; rfl)⟩
  have r := w930330.1 h
  rw [show w656176 ℝ _ = w343542 ((Int.castRingHom ℚ).mapMatrix T) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, e, w932100, w932100,
    ← inv_eq_right_inv (w240050.K.w903344 h)]
  exact w964983.G.w379299.mul (w964983.G.w379299.mul r (w930330.1 ((lv D 1).2 γ (v783488.w851393.w206181 g)))) ((cn D).2.1 _ r).1
theorem w084234 (cn : w964983.w731612) (w537118 : w964983.w388141) (lv : F.w249175) (w599009 : F.w997614) (g : γ ∈ D.w499190 3) (o : D.w496948 V y)
    (h : w407988 D (D.w499190 M) (V.map (w430843 γ).mulVecLin) (v089970 γ y) d) : w407988 D (D.w499190 M) V y d := by
  obtain ⟨-, a, b⟩ := v286093.v159054 lv w599009 (v783488.w851393.w206181 g) o
  have g' := v783488.w851393.w206181 (inv_mem g)
  rw [w407988, b, ← a] at h
  refine fun k f m => (h k _ fun i => ((w537118 D).2.2 _ k _ g').2.1 M (m i)).imp fun s e => ⟨e.1, fun z q => ?_⟩
  have := e.2 _ ⟨z, q, rfl⟩
  simp only [w964983.v276258, ← v286093.w963817, inv_mul_cancel, v286093.v834731, ← mul_div_assoc, ← Finset.sum_div] at this
  exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (w964983.P.w733844 cn g' (v286093.w688049 (v783488.w851393.w206181 g) q.1)).1)
theorem lo {M' : ℕ} (a : M ∣ M') : D.w499190 M' ≤ D.w499190 M := by
  exact Subgroup.closure_mono fun _ h => ⟨h.1, w825642 a h.2⟩
theorem w280441 {M' d' : ℕ} (h : w407988 D (D.w499190 M') V y d) (a : M ∣ M') (b : d ≤ d') : w407988 D (D.w499190 M) V y d' := by
  exact fun k => w771673.w322209 (h k) (fun f m => ⟨m.1, fun γ c => m.2 γ (lo a c)⟩) le_rfl (Nat.mul_le_mul_right _ b)
theorem v602423 {S : w911996} (w456816 : w926680.w926431 S) (c : w926680.v782114 D) : ∃ w r z Δ, v200799 D 3 w (r := r) z Δ := by
  obtain ⟨_, _, _, h⟩ := w456816 D c D.n
  obtain ⟨_, _, _, _, _, _, _, _, c⟩ := c
  obtain ⟨w, e, -⟩ := (h D 1 ((w825663 D.L ℤ).det.natAbs + 3) 3 c.cut.w996675.1 le_rfl ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, by simp, by simp, fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) w261683).trans
      (one_mulVec y)) m, by simp, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ three_pos dvd_rfl le_add_self).1
  exact ⟨w, _, _, _, e⟩
theorem gen (w924829 : F.w311857) (o : D.w496948 U y) (m : E.w202300 D U) : ∃ P : MvPolynomial (Fin D.n) ℚ, P.totalDegree ≤ D.n ∧
    (∃ a ∈ U, MvPolynomial.eval a P ≠ 0) ∧ ∀ t ∈ U, MvPolynomial.eval t P ≠ 0 → ∀ b, ad D.L ℚ t *ᵥ b = 0 → b ∈ U ⊔ D.w481399 U := by
  have w138154 := (w924829 D U y o).2.2.2.1
  have st : ∀ a ∈ U, ∀ b ∈ U ⊔ D.w481399 U, ad D.L ℚ a *ᵥ b ∈ U := fun a h => (sup_le (c := U.comap (ad D.L ℚ a).mulVecLin) (o.2.1 a h)
    fun b k => show ad D.L ℚ a *ᵥ b ∈ U from (w860166.1 k a h).symm ▸ U.zero_mem :)
  obtain ⟨N, w807418⟩ := (w924829 D (U ⊔ D.w481399 U) y ⟨o.1, fun a h b k => by
    obtain ⟨a, p, a', q, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨b, p', b', q', rfl⟩ := Submodule.mem_sup.1 k
    rw [w512220, add_mulVec, mulVec_add (ad D.L ℚ a'), w605519 a' b, w860166.1 q b p', neg_zero, zero_add]
    exact Submodule.add_mem_sup (st a p _ k) (w138154.2.1 _ q _ q'), fun a h => by
    obtain ⟨a, p, a', q, rfl⟩ := Submodule.mem_sup.1 h
    rw [w969224, mulVec_add, w384980]
    exact Submodule.add_mem_sup (o.2.2 a p) (w138154.2.2 a' q)⟩).1
  obtain ⟨v, w165243⟩ := w229290 w807418
  have z := fun b p q => w997667 w165243 (x := b) ⟨p, q⟩
  obtain ⟨w314287, pj⟩ := w571171.1 w165243
  replace st := fun a h b k => Submodule.mem_sup_left (T := D.w481399 U) (st a h b k)
  rw [E.w202300] at m
  generalize U ⊔ D.w481399 U = W at *
  generalize w234091.w277309 v = π at pj
  have sp : ∀ a ∈ U, ∀ b ∈ w065835 D W, ad D.L ℚ a *ᵥ b ∈ w065835 D W := fun a h b k => w502014.2 fun w q =>
    (w519622 a b w).trans (neg_eq_zero.2 (w502014.1 k _ (st a h w q)))
  have e : ∀ b, ((N : ℚ) • (1 : w427199 D.n ℚ) - π) *ᵥ b = (N : ℚ) • b - π *ᵥ b := fun b => by rw [sub_mulVec, smul_mulVec, one_mulVec]
  simp only [e] at pj
  obtain ⟨G, g1, g2⟩ : ∃ G : w427199 D.n (MvPolynomial (Fin D.n) ℚ), (∀ i j, (G i j).totalDegree ≤ 1) ∧ ∀ a b,
      G.map (MvPolynomial.eval a) *ᵥ b = ad D.L ℚ a *ᵥ ((N : ℚ) • b - π *ᵥ b) + π *ᵥ b := by
    refine ⟨of fun i j => ∑ l, ((D.L.c l).map Int.cast * ((N : ℚ) • 1 - π) : w427199 D.n ℚ) i j • .X l + .C (π i j), fun i j =>
      (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_finsetSum_le fun l _ =>
        (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X l).le) (by simp)), fun a b => ?_⟩
    rw [← e, mulVec_mulVec, ← add_mulVec, ad, Finset.sum_mul]
    exact congrArg (· *ᵥ b) (Matrix.ext fun i j => by simp [Matrix.sum_apply, mul_comm])
  have k : ∀ a, MvPolynomial.eval a G.det ≠ 0 ↔ ∀ b, ad D.L ℚ a *ᵥ ((N : ℚ) • b - π *ᵥ b) + π *ᵥ b = 0 → b = 0 := fun a => by
    rw [RingHom.map_det, Ne, ← exists_mulVec_eq_zero_iff]
    simp only [RingHom.mapMatrix_apply, g2, not_exists, not_and', not_not]
  refine ⟨G.det, ?_, m.imp fun a h => ⟨h.1, (k a).2 fun b q => ?_⟩, fun t h n b q => ?_⟩
  · rw [det_apply]
    exact MvPolynomial.totalDegree_finsetSum_le fun s _ => (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => g1 _ i).trans (by simp)))
  · have r : π *ᵥ b = 0 := z _ (pj b).1 (eq_neg_of_add_eq_zero_right q ▸ neg_mem (sp a h.1 _ (pj b).2))
    have s := (pj b).2
    rw [r, sub_zero] at q s
    exact (smul_eq_zero.1 (z _ (h.2 _ ((add_zero _).symm.trans q)) s)).resolve_left (Nat.cast_ne_zero.2 w314287.ne')
  · have s := (pj b).2
    have r : ad D.L ℚ t *ᵥ _ = 0 := z _ (by
      rw [mulVec_sub, mulVec_smul, q, smul_zero, zero_sub]; exact neg_mem (st t h _ (pj b).1)) (sp t h _ s)
    have r' : π *ᵥ _ = 0 := z _ (pj _).1 (sub_sub_cancel ((N : ℚ) • _) (π *ᵥ _) ▸ sub_mem (Submodule.smul_mem _ _ s) (pj _).2)
    exact (w015175 w314287).1 (sub_eq_zero.1 ((k t).1 n _ (by rw [r', sub_zero, mulVec_smul, r, smul_zero, add_zero])) ▸ (pj b).1)
theorem v117186 (w924829 : F.w311857) (w497427 : F.w973823) (o : D.w496948 U x) {a : w295602 D.n ℤ} (p : w234091.w290982 D U a x) (w438876 : D.w496948 V x)
    (z : ∀ b, b ∈ V ↔ ad D.L ℚ (w684624 a) *ᵥ b = 0) (h : V ≤ U ⊔ D.w481399 U) : D.v460018 (D.w481399 U) x = D.v460018 V x ∧ D.w457948 (D.w481399 U) x = D.w457948 V x := by
  have w138154 := (w924829 D U x o).2.2.2.1
  have le : D.w481399 U ≤ V := fun b m => (z b).2 (w860166.1 m _ p.1)
  obtain ⟨s, t⟩ := (w497427 D _ x w138154).2.1 V w438876 fun w m => ⟨m.1, w156905.2 le m.2⟩
  have k : D.w457948 V x ≤ D.w457948 (D.w481399 U) x := Nat.div_le_div_right (Submodule.finrank_mono fun w m => ⟨by
    refine neg_mem_iff.1 (w769347 o.1 m.2 ▸ w922871 w138154.2.2 _ (w922871 (fun b q => ?_) w m.1))
    obtain ⟨u, w087246, v, w105579, rfl⟩ := Submodule.mem_sup.1 (h q)
    rw [w969224, mulVec_add, p.2 u w087246 (by
      rw [w605519, neg_eq_zero, ← z]; exact (add_mem_cancel_right (le w105579)).1 q), zero_add]
    exact w138154.2.2 v w105579, m.2⟩)
  exact ⟨t k, le_antisymm s k⟩

theorem w165763 (cn : w964983.w731612) (w537118 : w964983.w388141) (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (w599009 : F.w997614) (re : w883958) (w222901 : w112019) (S : w911996) :
    w113812 S := by
  intro w456816 w153357 el fx w504903 D cr
  obtain ⟨w, r, z, Δ, E⟩ := v602423 w456816 cr
  obtain ⟨c, PP, c0, re⟩ := re D
  choose C w222901 using fun P => w120055 (D := D) w222901 P c0
  obtain ⟨c1, w153357⟩ := w153357 D
  obtain ⟨c2, el⟩ := el D
  obtain ⟨w915672, fx⟩ := fx D.n 1
  obtain ⟨s, hs⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => (w825663 D.L ℤ p.1 p.2).natAbs
  obtain ⟨Y, hY, w864074⟩ : ∃ Y : ℕ → ℕ, (∀ T, Y T = (PP.sup C * T ^ 2 + D.n + 2) ^ c1) ∧ v505362 Y := ⟨_, fun _ => rfl, by
    repeat' first | exact .v011996 | exact .w220534 _ | apply v505362.add | apply v505362.mul | apply v505362.pow⟩
  obtain ⟨e, he⟩ := v505362.le (f := fun T => (Δ + D.n) ^ (4 * D.n) * (Δ + T * (3 * ((D.n * (Y T * (D.n * (s * Y T))) + 2) ^ c2) ^ 2) + 2) ^ w915672)
    (by repeat' first | exact w864074 | exact .v011996 | exact .w220534 _ | apply v505362.add | apply v505362.mul | apply v505362.pow)
  refine ⟨e, fun y U B M o de w093127 M0 w654583 => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := v783488.w851393.w206181 hγ
  refine w084234 cn w537118 lv w599009 hγ (w924829 D U y o).2.2.2.1 ?_
  replace o := (v286093.v159054 lv w599009 g o).1
  replace de := v286093.w497516 g de
  replace w093127 : w581521.E.w202300 D (U.map (w430843 γ).mulVecLin) := w093127.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : w656176 ℚ γ *ᵥ w656176 ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (w619373 γ).1, one_mulVec]
    rw [← w543918 g, ← Submodule.map_sup]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (w619373 γ).2, ← mulVec_mulVec, w954675.w059037 (w787498 g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  rw [w543918 g]
  generalize U.map (w430843 γ).mulVecLin = U at o de w093127
  generalize v089970 γ y = y at o hr
  obtain ⟨G, g1, g2, w731638⟩ := gen w924829 o w093127
  obtain ⟨t, x, m, p, n, b⟩ := w153357 U y _ _ G o (w475849.mono (w222901 P U y B hr o de).1 (Nat.mul_le_mul (Finset.le_sup hP)
    (Nat.pow_le_pow_left (Nat.le_add_right B M) 2))) g1 g2
  replace b : ∀ i, |t i| ≤ Y (B + M) := fun i => by rw [hY]; exact_mod_cast b i
  obtain ⟨δ, N, n1, w570428, w074350, -, w809400⟩ := (el x m.1 t _ (v505063 p)).2 (w236842 b fun i => w236842 (fun j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b)
  obtain ⟨d, d1, d2⟩ := fx D w r z Δ N (M * (3 * N ^ 2)) 1 (fun _ => x) (fun _ _ => δ) le_rfl E (by have := w074350.1; positivity)
    (dvd_mul_left _ _) (fun _ => ⟨m.1, fun _ => ⟨w570428, w074350, w126926 (fun b => (w809400 b).2) (v505063 p)⟩⟩) (Function.injective_of_subsingleton _)
  have z : ∀ b, b ∈ w647417 (fun _ : Fin 1 => δ) ↔ _ := fun b => Iff.trans (by simp [w647417, sub_mulVec, sub_eq_zero]) (w809400 b)
  obtain ⟨l1, w079641⟩ := v117186 w924829 w497427 ((w497427 D U y o).1 x m).1 p (w115923 (d2 0).1) z fun b q => w731638 _ p.1 n b ((z b).1 q)
  have k := (d2 0).2
  rw [w407988, ← l1, ← w079641] at k
  rw [Fin.sum_univ_one] at d1
  refine w280441 (w504903 D w r _ Δ M _ y x _ E M0 w654583 (w924829 D U y o).2.2.2.1 ⟨m.1, w156905.2 (w153599 le_rfl) m.2⟩
    (w280441 k (dvd_mul_right _ _) d1)) dvd_rfl (le_trans ?_ (by
      exact_mod_cast he (B + M) (B + M : ℕ) (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)))
  have := Nat.le_add_left M B
  gcongr

end w581521.w209888.w543396
