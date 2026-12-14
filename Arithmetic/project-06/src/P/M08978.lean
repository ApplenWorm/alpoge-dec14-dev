import P.M65069

noncomputable section
namespace w439130.w660845
open w439130.D hiding w049288 w943200 w456038 w601201 w556601 w792882 w003172 w075576 w093960 w172429
open Polynomial

section
variable {K : Type} [Field K]

private theorem w065945 {a : ℕ} {n m : ℤ} {u : K[X][X]} (h : n = m) (hu : w654877 a n u) : w654877 a m u := h ▸ hu

private theorem v809282 {G : K[X][X]} (u : K[X][X]) : G ∣ u %ₘ G - u := by
  have e := modByMonic_add_div u G
  exact ⟨-(u /ₘ G), by linear_combination e⟩

private theorem w731412 {G : K[X][X]} {t0 s0 : K} (h0 : w672347 G t0 s0 = 0) (u : K[X][X]) :
    w672347 (u %ₘ G) t0 s0 = w672347 u t0 s0 := by
  conv_rhs => rw [← modByMonic_add_div u G]
  simp only [w672347, eval_add, eval_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

private theorem w886030 {p : ℕ} {G b c : K[X][X]} {Δ : K[X]} {q qs w020806 R R' : K[X][X]}
    (h : v208099 p G b c Δ q qs w020806 R R') : v208099 p G b c Δ q qs w020806 (R %ₘ G) (R' %ₘ G) := by
  unfold D.v208099 at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have e := dvd_sub h1 (v809282 R)
    rwa [sub_sub, add_sub_cancel] at e
  · have e := dvd_sub h2 (v809282 R')
    rwa [sub_sub, add_sub_cancel] at e

private theorem w883142 (h : K[X]) (u : K[X][X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  classical
  have hc : ∀ f : K[X] → K[X], f 0 = 0 → ∀ i,
      (∑ j ∈ u.support, monomial j (f (u.coeff j))).coeff i = f (u.coeff i) := by
    intro f hf i
    rw [finset_sum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hi
    · rfl
    · have hz : u.coeff i = 0 := by simpa using hi
      rw [hz, hf]
  have w157548 : ∀ i, (∑ j ∈ u.support, monomial j (u.coeff j / h)).coeff i = u.coeff i / h :=
    hc (fun x => x / h) (by simp)
  have w245098 : ∀ i, (∑ j ∈ u.support, monomial j (u.coeff j % h)).coeff i = u.coeff i % h :=
    hc (fun x => x % h) (by simp)
  refine ⟨∑ j ∈ u.support, monomial j (u.coeff j / h), _, ?_, w245098⟩
  ext1 i
  rw [coeff_add, coeff_C_mul, w157548, w245098]
  exact (EuclideanDomain.div_add_mod _ _).symm

private theorem w317457 {a N : ℕ} {h : K[X]} (hh : h ≠ 0) {u ρ : K[X][X]} (hu : u.natDegree < N)
    (hρ : ∀ i, ρ.coeff i = u.coeff i % h) : w654877 a (((h.natDegree + a * (N - 1) : ℕ) : ℤ) - 1) ρ := by
  intro i hi
  have hui : u.coeff i ≠ 0 := by
    intro h0
    apply hi
    rw [hρ, h0, EuclideanDomain.zero_mod]
  have w999028 : i ≤ N - 1 := by
    have := le_natDegree_of_ne_zero hui
    omega
  have w795580 : (ρ.coeff i).natDegree < h.natDegree := by
    apply natDegree_lt_natDegree hi
    rw [hρ]
    exact degree_mod_lt _ hh
  have hai : a * i ≤ a * (N - 1) := Nat.mul_le_mul_left a w999028
  have key : (((ρ.coeff i).natDegree + a * i + 1 : ℕ) : ℤ) ≤ ((h.natDegree + a * (N - 1) : ℕ) : ℤ) := by
    exact_mod_cast (by omega : (ρ.coeff i).natDegree + a * i + 1 ≤ h.natDegree + a * (N - 1))
  push_cast at key ⊢
  linarith

private theorem w219763 {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R S) (x : S) :
    ∃ y : S, x * y = algebraMap R S (Algebra.norm R x) := by
  have hχ : aeval x (Algebra.leftMulMatrix b x).charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  refine ⟨-((-1) ^ Fintype.card ι * aeval x (Algebra.leftMulMatrix b x).charpoly.divX), ?_⟩
  have e := congrArg (aeval x) (X_mul_divX_add (Algebra.leftMulMatrix b x).charpoly)
  rw [hχ, map_add, map_mul, aeval_X, aeval_C] at e
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff]
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (-(-1 : S) ^ Fintype.card ι) * e

private theorem w837325 {G H : K[X][X]} (hG : G.Monic) (hirr : Irreducible G) (hH : ¬ G ∣ H) :
    ∃ h : K[X], h ≠ 0 ∧ ∃ w357067 : K[X][X], G ∣ C h - H * w357067 := by
  haveI : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hirr.prime
  let pb := AdjoinRoot.powerBasis' hG
  haveI : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis pb.basis
  haveI : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis pb.basis
  refine ⟨Algebra.norm K[X] (AdjoinRoot.mk G H), ?_, ?_⟩
  · rw [Ne, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]
    exact hH
  · obtain ⟨y, hy⟩ := w219763 pb.basis (AdjoinRoot.mk G H)
    obtain ⟨w357067, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨w357067, AdjoinRoot.mk_eq_mk.mp ?_⟩
    rw [map_mul, hy, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

private theorem w805108 (h0 : w399559) {a N : ℕ} {G u : K[X][X]} {n : ℤ} (hG : w654877 a (a * N) G) (hu : w654877 a n u) :
    w654877 a (n + a * N - a - 1) (v597811 G u) := by
  obtain ⟨hmul, w081924, -, hdt, w197245, -⟩ := h0 K a
  have e1 := hmul _ _ _ _ (w197245 _ _ hG) (hdt _ _ hu)
  have e2 := hmul _ _ _ _ (hdt _ _ hG) (w197245 _ _ hu)
  exact (w081924 _ _ _ (w065945 (by ring) e1) (w065945 (by ring) e2)).2

private theorem w714030 (h0 : w399559) {a N : ℕ} {G X Y : K[X][X]} {h : K[X]} {n : ℤ} (hG : G.Monic)
    (hN : G.natDegree = N) (hwG : w654877 a (a * N) G) (hh : h ≠ 0) (hd : G ∣ C h * Y - X) (hX : w654877 a n X) :
    w654877 a (n - h.natDegree) (Y %ₘ G) := by
  obtain ⟨-, -, -, -, -, w245098, hC, -⟩ := h0 K a
  have e : C h * (Y %ₘ G) = X %ₘ G := by
    have e1 : C h * (Y %ₘ G) = (C h * Y) %ₘ G := by
      simpa only [smul_eq_C_mul] using (smul_modByMonic h Y).symm
    rw [e1]
    exact modByMonic_eq_of_dvd_sub hG hd
  have hw := (w245098 N n G X hG hN hwG hX).1
  rw [← e] at hw
  exact (hC _ h _ hh).mp (w065945 (by ring) hw)

end

theorem w955193 (h0 : w399559) (h2 : w075576) (h3 : w556601) (h4 : w792882) : w093960 := by
  intro K _ _ p _ _ a N G b c Δ hA hp t0 s0 t1 w736210 hΔ
  obtain ⟨hmul, w081924, hmono, -, w197245, -, -, w295639⟩ := h0 K a
  obtain ⟨q, qs, w020806, R, R', hrep, ⟨w447218, w248190⟩, hR'⟩ := h2 K p a N G b c Δ hA hp
  obtain ⟨w579870, w745081, hsum, w313712⟩ := h3 K p a N G b c Δ hA
  have hH := h4 K p a N G b c Δ hA hp R R' hR'
  have w350689 : (1 : ℤ) ≤ a := by exact_mod_cast hA.a1
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.N2
  have haN : (1 : ℤ) ≤ (a : ℤ) * N - a := by nlinarith
  have hp0 : (1 : ℤ) ≤ p := by
    have := (Fact.out : p.Prime).one_lt
    omega
  have hp1 : ((p - 1 : ℕ) : ℤ) = p - 1 := by omega
  have w038838 : (p : ℤ) ≤ v407895 p N := by exact_mod_cast Nat.le_add_right p _
  have hk : ((w456038 p N + 2 * a * N : ℕ) : ℤ) = (w456038 p N : ℤ) + 2 * a * N := by push_cast; ring
  have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by
    have := hA.N2
    omega
  have w814908 : w654877 a (a * N - a) (derivative G) := w197245 _ _ hA.w289551
  have w764202 : w654877 a ((p - 1 : ℕ) : ℤ) (w504903 p : K[X][X]) := by
    have := w295639 (p - 1) 0
    rwa [pow_zero, mul_one, mul_zero, add_zero] at this
  have w561710 := (w081924 _ _ _ (w805108 h0 hA.w289551 w447218)
    (hmono _ _ _ (by linarith) (hmul _ _ _ _ (hmul _ _ _ _ w814908 w764202) w248190))).2
  have w298907 := w805108 h0 hA.w289551 w248190
  obtain ⟨h, hh, w357067, hHs⟩ := w837325 hA.monic hA.w403806 hH
  obtain ⟨A1, w528493⟩ : ∃ A1, A1 = (C (Δ ^ p) * w357067 * R') %ₘ G := ⟨_, rfl⟩
  obtain ⟨A2, w298048⟩ : ∃ A2, A2 = (-(C (Δ ^ p) * w357067 * v597811 G R')) %ₘ G := ⟨_, rfl⟩
  obtain ⟨m1, w288486, hA1, w653026⟩ := w883142 h A1
  obtain ⟨w066881, w468430, hA2, w337119⟩ := w883142 h A2
  have w417284 : G ≠ 1 := by
    intro e
    have h1 := hA.deg
    rw [e, natDegree_one] at h1
    have := hA.N2
    omega
  have w308848 : A1.natDegree < N := by
    rw [w528493, ← hA.deg]
    exact natDegree_modByMonic_lt _ hA.monic w417284
  have w051514 : A2.natDegree < N := by
    rw [w298048, ← hA.deg]
    exact natDegree_modByMonic_lt _ hA.monic w417284
  have w484248 := w317457 (a := a) hh w308848 w653026
  have w684087 := w317457 (a := a) hh w051514 w337119
  have hcast : ((h.natDegree + a * (N - 1) : ℕ) : ℤ) = h.natDegree + a * N - a := by
    rw [Nat.cast_add, Nat.cast_mul, hN1]
    ring
  have d1 : G ∣ A1 - C (Δ ^ p) * w357067 * R' := by
    rw [w528493]
    exact v809282 _
  have d2 : G ∣ A2 + C (Δ ^ p) * w357067 * v597811 G R' := by
    rw [w298048, ← sub_neg_eq_add]
    exact v809282 _
  have w389067 := w579870 q qs w020806 R R' hrep
  have w575353 := w886030 (hsum _ _ _ _ _ _ _ _ _ _ (hsum _ _ _ _ _ _ _ _ _ _ w313712 (w745081 (-m1) _ _ _ _ _ w389067))
    (w745081 (-w066881) _ _ _ _ _ hrep))
  have dX : G ∣ C h * (C (Δ ^ p) + -m1 * (v597811 G R - derivative G * w504903 p * R') + -w066881 * R) -
      (w288486 * (v597811 G R - derivative G * w504903 p * R') + w468430 * R) := by
    have e : C h * (C (Δ ^ p) + -m1 * (v597811 G R - derivative G * w504903 p * R') + -w066881 * R) -
        (w288486 * (v597811 G R - derivative G * w504903 p * R') + w468430 * R) =
        C (Δ ^ p) * (C h - (R' * v597811 G R - R * v597811 G R' - derivative G * w504903 p * R' ^ 2) * w357067) -
          (v597811 G R - derivative G * w504903 p * R') * (A1 - C (Δ ^ p) * w357067 * R') -
          R * (A2 + C (Δ ^ p) * w357067 * v597811 G R') := by
      rw [hA1, hA2]
      ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hHs _) (dvd_mul_of_dvd_right d1 _)) (dvd_mul_of_dvd_right d2 _)
  have w399664 : G ∣ C h * (0 + -m1 * v597811 G R' + -w066881 * R') - (w288486 * v597811 G R' + w468430 * R') := by
    have e : C h * (0 + -m1 * v597811 G R' + -w066881 * R') - (w288486 * v597811 G R' + w468430 * R') =
        -(v597811 G R' * (A1 - C (Δ ^ p) * w357067 * R')) - R' * (A2 + C (Δ ^ p) * w357067 * v597811 G R') := by
      rw [hA1, hA2]
      ring
    rw [e]
    exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right d1 _)) (dvd_mul_of_dvd_right d2 _)
  have w943191 := (w081924 _ _ _ (hmul _ _ _ _ w484248 w561710) (hmono _ _ _ (by linarith) (hmul _ _ _ _ w684087 w447218))).1
  have w543101 := (w081924 _ _ _ (hmul _ _ _ _ w484248 w298907) (hmono _ _ _ (by linarith) (hmul _ _ _ _ w684087 w248190))).1
  have w305524 := w714030 h0 hA.monic hA.deg hA.w289551 hh dX w943191
  have w828434 := w714030 h0 hA.monic hA.deg hA.w289551 hh w399664 w543101
  by_cases w573381 : w672347 R t0 s0 + w672347 R' t0 s0 * t1 = 0
  swap
  · exact ⟨q, qs, w020806, R, R', hrep, And.intro (hmono _ _ _ (by linarith) w447218) (hmono _ _ _ (by linarith) w248190), w573381⟩
  by_cases w672845 : w672347 (v597811 G R - derivative G * w504903 p * R') t0 s0 + w672347 (v597811 G R') t0 s0 * t1 = 0
  swap
  · exact ⟨_, _, _, _, _, w389067, And.intro (hmono _ _ _ (by linarith) w561710) (hmono _ _ _ (by linarith) w298907), w672845⟩
  refine ⟨_, _, _, _, _, w575353, And.intro (hmono _ _ _ (by linarith) w305524) (hmono _ _ _ (by linarith) w828434), ?_⟩
  rw [w731412 w736210, w731412 w736210]
  intro hz
  apply pow_ne_zero p hΔ
  simp only [w672347, eval_add, eval_mul, eval_neg, eval_sub, eval_C, eval_pow, eval_zero] at hz w573381 w672845
  linear_combination hz + ((m1.eval (C s0)).eval t0) * w672845 + ((w066881.eval (C s0)).eval t0) * w573381

end w439130.w660845
