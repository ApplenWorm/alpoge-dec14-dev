module
public import P.M92193
public import P.M44045
public import P.M21709
public import P.M71587
public import P.M60464

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module w563048.V w655421

namespace w439130.w250134

variable {F K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [w523590 k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] {η : Frame F K}

namespace Frame

private theorem w234363 {R E : Type*} [CommRing R] [Field E] [Algebra R E] {p : E[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {v : E} (w573381 : p.eval₂ (RingHom.id E) v = 0) :
    IsIntegral R v := by
  obtain ⟨q, hq, -, w693447⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R E) E)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at w573381
  exact isIntegral_trans v ⟨q, w693447, w573381⟩

private theorem w832714 {z u : K} (hz : Transcendental F z)
    (h : ∀ P : v921748 k L, 0 ≤ P.v121985 (algebraMap K L z) → 0 ≤ P.v121985 (algebraMap K L u)) :
    IsIntegral (Algebra.adjoin F {z}) u := by
  set A := Algebra.adjoin F {z}
  have hA : ∀ y ∈ Algebra.adjoin k {algebraMap K L z}, IsIntegral A y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact isIntegral_algebraMap (R := A) (x := (⟨z, Algebra.self_mem_adjoin_singleton F z⟩ : A))
    | algebraMap c =>
      exact ((Algebra.IsIntegral.isIntegral (R := F) c).map (IsScalarTower.toAlgHom F k L)).tower_top
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  obtain ⟨p, pm, hp⟩ := (v844292 (w798476 k L hz) _).2 h
  have hu : IsIntegral A (algebraMap K L u) :=
    w234363
      (pm.map (algebraMap (Algebra.adjoin k {algebraMap K L z}) L))
      (fun i => by rw [coeff_map]; exact hA (p.coeff i : L) (p.coeff i).2)
      (by rw [eval₂_map, RingHom.id_comp]; exact hp)
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K L) (algebraMap K L).injective).1 hu

omit [IsAlgClosed k] [w523590 k L] in
private theorem w671389 (P : v921748 k L) {t : L} (ht : P.1 t ≤ 1) (Q : k[X]) :
    0 ≤ P.v121985 (aeval t Q) := by
  have hc (a : k) : P.1 (algebraMap k L a) ≤ 1 := (P.w866371 _).1 (by rw [P.w621130])
  rw [v921748.w866371]
  induction Q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact hc a
  | add p q hp hq => rw [map_add]; exact (P.1.map_add _ _).trans (max_le hp hq)
  | monomial n a _ =>
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow]
    exact mul_le_one' (hc a) (pow_le_one' ht _)

theorem w418707 {D : ℕ} {u : K}
    (h : ∀ P : v921748 k L, D * min 0 (P.v121985 (algebraMap K L η.T)) ≤ P.v121985 (algebraMap K L u)) : η.v702672 D u := by
  have hT := η.transcendental
  have w404670 : algebraMap K L η.T ≠ 0 := (_root_.map_ne_zero _).2 hT.ne_zero
  refine ⟨w832714 k L hT fun P hP => ?_, ?_⟩
  · have := h P
    rwa [min_eq_left hP, mul_zero] at this
  rcases eq_or_ne u 0 with rfl | hu
  · rw [zero_div]
    exact isIntegral_zero
  refine w832714 k L (fun c => hT (IsAlgebraic.inv_iff.1 c)) fun P hP => ?_
  rw [map_inv₀, ← zpow_neg_one, v921748.w674486] at hP
  rw [map_div₀, map_pow, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg,
    P.v232594 ((_root_.map_ne_zero _).2 hu) (zpow_ne_zero _ w404670), v921748.w674486]
  have := h P
  rw [min_eq_right (by linarith)] at this
  linarith

theorem w402709 {x g : K} (hx : Transcendental F x) (hμ : η.μ = g * w093574 F η.T x) {D : ℕ}
    (h : ∀ P : v921748 k L, w084503 k (algebraMap K L η.T) P + D * min 0 (P.v121985 (algebraMap K L η.T)) ≤
      P.v121985 (algebraMap K L g)) {w : ℕ} {s : K} (hs : s ∈ v124024 F k L x w) :
    η.v702672 (w * D) (η.triv w s) := by
  have hsep := w798476 k L η.transcendental
  have hmem : algebraMap K L (s * w093574 F η.T x ^ w) ∈ w943667 k (algebraMap K L η.T) w :=
    v067581.1 ((w955069 hx η.transcendental).1 hs)
  have he : η.triv w s = s * w093574 F η.T x ^ w * g ^ w := by rw [w898769, hμ]; ring
  refine w418707 k L fun P => ?_
  rw [he, map_mul (algebraMap K L) _ (g ^ w), map_pow (algebraMap K L) g]
  rcases eq_or_ne (algebraMap K L (s * w093574 F η.T x ^ w) * algebraMap K L g ^ w) 0 with h0 | h0
  · rw [h0, show P.v121985 (0 : L) = 0 by simp [v921748.v121985]]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
  have hb := (w904456 h1).1 hmem P
  rw [Finsupp.smul_apply, smul_eq_mul, w038727 hsep] at hb
  rw [P.v232594 h1 h2, ← zpow_natCast (algebraMap K L g), v921748.w674486]
  have := mul_le_mul_of_nonneg_left (h P) (show (0 : ℤ) ≤ w by positivity)
  rw [Nat.cast_mul]
  nlinarith

theorem w007702 {x : K} (hx : Transcendental F x) {Λ : F[X]}
    (hμ : η.μ = aeval η.T Λ * w093574 F η.T x) {D : ℕ} (hD : Λ.natDegree ≤ D + 1)
    (h : ∀ P : v921748 k L, P.1 (algebraMap K L η.T) ≤ 1 →
      P.v121985 (algebraMap K L η.T - algebraMap k L (P.ev (algebraMap K L η.T))) = 1 ∨
        aeval (P.ev (algebraMap K L η.T)) Λ = 0)
    {w : ℕ} {s : K} (hs : s ∈ v124024 F k L x w) : η.v702672 (w * D) (η.triv w s) := by
  have hT := η.transcendental
  have hsep := w798476 k L hT
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  set t := algebraMap K L η.T with ht
  have w592256 : Transcendental k t := hsep.1
  have w437587 : Λ ≠ 0 := by
    rintro rfl
    exact η.w559037 (by rw [hμ, map_zero, zero_mul])
  set w501193 := Λ.map (algebraMap F k)
  have w322707 : w501193 ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F k).injective).2 w437587
  have w713276 : aeval t w501193 ≠ 0 := fun e => w592256 ⟨w501193, w322707, e⟩
  refine w402709 k L hx hμ (fun P => ?_) hs
  rw [← aeval_algebraMap_apply, ← ht, ← aeval_map_algebraMap k]
  rcases le_or_gt 0 (P.v121985 t) with h0 | h0
  · rw [min_eq_left h0, mul_zero, add_zero]
    have hle : P.1 t ≤ 1 := (P.w866371 t).1 h0
    have hsub : t - algebraMap k L (P.ev t) ≠ 0 := fun e =>
      w592256 (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap _)
    have hpos : 0 < P.v121985 (t - algebraMap k L (P.ev t)) := (P.v456744 hsub).2 (P.w350113 hle)
    have hdx : w084503 k t P = P.v121985 (t - algebraMap k L (P.ev t)) - 1 := by
      have hd : w093574 k P.u t = w093574 k P.u (t - algebraMap k L (P.ev t)) := by
        rw [map_sub, Derivation.map_algebraMap, sub_zero]
      rw [w084503, hd, (w603569 P hsub (by exact_mod_cast hpos.ne')).2]
    rcases h P hle with h1 | h1
    · rw [hdx, h1, sub_self]
      exact w671389 k L P hle w501193
    have w432456 : w501193.IsRoot (P.ev t) := by rw [IsRoot, eval_map_algebraMap]; exact h1
    obtain ⟨R, hR⟩ := dvd_iff_isRoot.2 w432456
    have e : aeval t w501193 = (t - algebraMap k L (P.ev t)) * aeval t R := by
      rw [hR, map_mul, map_sub, aeval_X, aeval_C]
    rw [e] at w713276 ⊢
    rw [P.v232594 hsub (mul_ne_zero_iff.1 w713276).2, hdx]
    have := w671389 k L P hle R
    linarith
  rw [min_eq_right h0.le]
  have hdx : w084503 k t P = P.v121985 t - 1 := by
    rw [w084503, (w603569 P w592256.ne_zero (by exact_mod_cast h0.ne)).2]
  have hΛ : (Λ.natDegree : ℤ) * P.v121985 t ≤ P.v121985 (aeval t w501193) := by
    rcases Nat.eq_zero_or_pos w501193.natDegree with hn | hn
    · rw [← natDegree_map (algebraMap F k), hn, Nat.cast_zero, zero_mul, eq_C_of_natDegree_eq_zero hn,
        aeval_C, P.w621130]
    have := congrArg (fun D => D P) (w611854 t hn)
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
      Finsupp.smul_apply, smul_eq_mul, w042603] at this
    rw [max_eq_left (show (0 : ℤ) ≤ -P.v121985 t by linarith), natDegree_map] at this
    have := le_max_left (-P.v121985 (aeval t w501193)) 0
    nlinarith
  rw [hdx]
  have hD' : (Λ.natDegree : ℤ) ≤ D + 1 := by exact_mod_cast hD
  nlinarith

end Frame

end w439130.w250134
