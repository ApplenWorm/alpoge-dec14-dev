import P.M10806

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.v169275.P
open w581521.w397618 MvPowerSeries Matrix
open w581521.w397618.w534253 hiding X ext

variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {p : ℕ} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ}
theorem w193957 {σ R : Type} [CommRing R] (i : σ) (F : MvPowerSeries σ R) : v592540 i F = pderiv i F :=
  MvPowerSeries.ext fun μ => (mul_comm _ _).trans (coeff_pderiv F μ).symm
theorem w127399 (G : w161820 m V p) (R : w583508 r) : CharP κ p := (CharP.charP_iff_prime_eq_zero G.1).2 ((map_natCast r p).symm.trans
  ((R.1 _).2 (w558391.w891931 (c := p) (by simpa using w991681 G) _ (by simp))))
theorem w355761 (hp : p.Prime) {a : m.A V ⊤} (h : a.1 ∈ T.w220534 V ⊤) : ∃ b : m.A V ⊤, b.1 ∈ T.w220534 V ⊤ ∧ a = b ^ p := by
  obtain ⟨_, ⟨k, -⟩, e⟩ := h
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq ‹w340002› hp.pos
  have : c.1 ∈ V := (V.valuation_le_one_iff _).1 ((pow_le_one_iff hp.ne_zero).1 ((map_pow _ _ _).symm.trans_le (w389279 k)))
  exact ⟨⟨_, m.w320738 this⟩, ⟨c, ⟨this, trivial⟩, rfl⟩, Subtype.ext (e.symm.trans (map_pow _ _ _))⟩
theorem w631318 {B L : Type} [CommRing B] [CommRing L] (χ : B →+* L) (δ : B →+ L) (l : ∀ a b, δ (a * b) = χ a * δ b + χ b * δ a)
    (b : B) (n : ℕ) : δ (b ^ (n + 1)) = (n + 1 : ℕ) * χ b ^ n * δ b := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, l, ih, map_pow]; push_cast; ring

theorem w400787 (G : w161820 m V p) (R : w583508 r) {c} (hc : c ∈ m.χ) {I : w529675 m} (h0 : r ⟨_, w705612 G c I⟩ ≠ 0) {L : Type} [Field L]
    (χ : κ →+* L) (δ : m.A V ⊤ →+ L) (l : ∀ a b, δ (a * b) = χ (r a) * δ b + χ (r b) * δ a) (z : ∀ b, δ (w470140 m V (I b)) = 0)
    (a : m.A V ⊤) : δ a = 0 := by
  have := w127399 G R
  obtain ⟨N, e⟩ := @And.right _ _ (v514491 T m V p G c hc I L) (Module.compHom L (χ.comp r)) δ l (by
    rintro a (h | ⟨b, h⟩)
    · obtain ⟨b, -, rfl⟩ := w355761 G.1 h
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero G.1.ne_zero
      rw [w631318 (χ.comp r) δ l, ← map_natCast χ, CharP.cast_eq_zero, map_zero, zero_mul, zero_mul]
    · exact (Subtype.ext h : w470140 m V (I b) = a) ▸ z b) a ⟨_, w705612 G c I⟩ rfl
  exact (mul_eq_zero.1 e).resolve_left ((map_pow (χ.comp r) _ N).trans_ne (pow_ne_zero N ((map_ne_zero χ).2 h0)))

theorem w689368 (R : w583508 r) (δ : m.A V ⊤ →+ κ) (l : ∀ a b, δ (a * b) = r a * δ b + r b * δ a) (z : ∀ a, a.1 ∈ T.w220534 V ⊤ → δ a = 0) :
    ∃ D : Derivation ℤ κ κ, ∀ a, D (r a) = δ a := by
  have s : ∀ a b, r a = r b → δ a = δ b := fun a b e => sub_eq_zero.1 ((map_sub δ a b).symm.trans (by
    have h := (R.1 (a - b)).1 (by rw [map_sub, e, sub_self])
    generalize a - b = a at h
    induction h using Submodule.span_induction with
    | mem a h => exact h.elim fun c k => z a ⟨c, ⟨w424625 k.1, trivial⟩, k.2.symm⟩
    | zero => exact map_zero δ
    | add a b _ _ x y => rw [map_add, x, y, add_zero]
    | smul a b h x => rw [smul_eq_mul, l, x, (R.1 b).2 h]; simp))
  choose a a' n q using w348245 R
  have k : ∀ y b b', y * r b' = r b → r b' * ((δ (a y) - y * δ (a' y)) / r (a' y)) = δ b - y * δ b' := fun y b b' e => by
    have := s (b' * a y) (b * a' y) (by rw [map_mul, map_mul, ← q, ← e]; ring)
    rw [l, l, ← q, ← e] at this
    rw [← mul_div_assoc, div_eq_iff (n y)]
    linear_combination this
  have o : δ 1 = 0 := z 1 (one_mem _)
  have w570428 : ∀ x y, r (a' x * a' y) ≠ 0 := fun x y => by simp [n]
  refine ⟨.mk' (AddMonoidHom.mk' (fun y => (δ (a y) - y * δ (a' y)) / r (a' y)) fun x y => mul_left_cancel₀ (w570428 x y)
    ((k _ (a x * a' y + a' x * a y) _ (by simp only [map_add, map_mul, ← q]; ring)).trans ?_)).toIntLinearMap fun x y =>
      mul_left_cancel₀ (w570428 x y) ((k _ (a x * a y) _ (by simp only [map_mul, ← q]; ring)).trans ?_), fun b => by
        simpa [o] using k _ b 1 (by simp)⟩
  all_goals
    have := n x
    have := n y
    simp only [map_add, map_mul, l, ← q, smul_eq_mul, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.mk'_apply]
    field_simp
    ring

theorem w629330 (ja : w412175) (pb : w606014) : w507291 := by
  classical
  rintro T m - V p κ - _ - r - G - R - can c hc I h e h0
  obtain rfl : ⟨_, w705612 G c I⟩ = h := Subtype.ext e.symm
  obtain ⟨Θ, θ⟩ := w456816 T m V p G c hc I fun z => h0 ((congrArg r (Subtype.ext z)).trans (map_zero r))
  generalize hH : (⟨_, w705612 G c I⟩ : m.A V ⊤) = H at h0 e
  let ι := T.ι.comp (m.A V ⊤).subtype
  have ii : Function.Injective ι := w644635.comp Subtype.val_injective
  choose N g hg using fun i (a : m.A V ⊤) => show ∃ (N : ℕ) (g : m.A V ⊤), ι (H ^ N) * w840833 Θ θ.c0 i (ι a) = ι g from
    (θ.reg a (.single i 1)).imp fun N ⟨g, x, y⟩ => ⟨⟨g, y a.2⟩, by rw [w511814, ← hH]; exact x⟩
  have n0 : ∀ n, r (H ^ n) ≠ 0 := fun n => by simp [h0]
  have k : ∀ i a h' g', ι h' * w840833 Θ θ.c0 i (ι a) = ι g' → r h' * (r (g i a) / r (H ^ N i a)) = r g' := fun i a h' g' e => by
    rw [← mul_div_assoc, div_eq_iff (n0 _), ← map_mul, ← map_mul]
    exact congrArg r (ii (by rw [map_mul, map_mul, ← hg, ← e]; ring))
  choose D hD using fun i => w689368 R (.mk' (fun a => r (g i a) / r (H ^ N i a)) fun a b => mul_left_cancel₀ (n0 (N i a + N i b))
    ((k i _ _ (H ^ N i b * g i a + H ^ N i a * g i b) (by simp only [map_add, map_mul, pow_add, ← hg]; ring)).trans (by
      simp only [map_add, map_mul, map_pow, pow_add]; field_simp))) (fun a b => mul_left_cancel₀ (n0 (N i a + N i b))
    ((k i _ _ (a * H ^ N i a * g i b + b * H ^ N i b * g i a) (by
      simp only [map_add, map_mul, pow_add, ← hg, Derivation.leibniz, smul_eq_mul]; ring)).trans (by
      simp only [map_add, map_mul, map_pow, pow_add, AddMonoidHom.mk'_apply]; field_simp))) fun a ⟨b, _, q⟩ => by
    simpa using k i a 1 0 (by simp [show ι a = v990159 T b from congrArg T.ι q.symm, w511814, θ.cs, coeff_C])
  replace k : ∀ i a h' g', ι h' * w840833 Θ θ.c0 i (ι a) = ι g' → r h' * D i (r a) = r g' := fun i a => hD i a ▸ k i a
  have w283628 : (of fun i b => w840833 Θ θ.c0 i (T.ι (m.z (I b)))) = 1 := Matrix.ext fun i j => by
    simp [w511814, θ.co, coeff_C, coeff_X, one_apply, Finsupp.single_left_inj]
  have w433190 : ∀ i b, ι 1 * w840833 Θ θ.c0 i (ι (w470140 m V (I b))) = ι (if i = b then 1 else 0) := fun i b => by
    rw [map_one, one_mul, apply_ite ι, map_one, map_zero]; exact congrFun₂ w283628 i b
  have du : ∀ i b, D i (r (w470140 m V (I b))) = if i = b then 1 else 0 := fun i b => by
    simpa [apply_ite r] using k i (w470140 m V (I b)) 1 _ (w433190 i b)
  have w245002 : ∀ (L : Type) [Field L] (χ : κ →+* L) (δ : m.A V ⊤ →+ L), (∀ a b, δ (a * b) = χ (r a) * δ b + χ (r b) * δ a) →
      ∀ a, δ a = ∑ i, δ (w470140 m V (I i)) * χ (D i (r a)) := fun L _ χ δ l a => sub_eq_zero.1 (w400787 G R hc (hH ▸ h0) χ
    (.mk' (fun a => δ a - ∑ i, δ (w470140 m V (I i)) * χ (D i (r a))) fun a b => by
      simp only [map_add, mul_add, Finset.sum_add_distrib]; ring) (fun a b => by
      simp only [AddMonoidHom.mk'_apply, l, map_mul, map_add, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        mul_left_comm (δ _), ← Finset.mul_sum]; ring) (fun b => by simp [du, apply_ite χ]) a)
  have sp : ∀ (L : Type) [Field L] (χ : κ →+* L) (δ : κ →+ L), (∀ a b, δ (a * b) = χ a * δ b + χ b * δ a) →
      ∀ y, δ y = ∑ i, δ (r (w470140 m V (I i))) * χ (D i y) := fun L _ χ δ l y => by
    obtain ⟨a, a', z, q⟩ := w348245 R y
    have s : ∀ a, δ (r a) = ∑ i, δ (r (w470140 m V (I i))) * χ (D i (r a)) :=
      w245002 L χ (δ.comp r.toAddMonoidHom) fun a b => (congrArg δ (map_mul r a b)).trans (l _ _)
    have := s a
    rw [← q, l, s a'] at this
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, mul_left_comm (δ _),
      ← Finset.mul_sum, add_right_inj] at this
    exact mul_left_cancel₀ ((map_ne_zero χ).2 z) this
  have := w127399 G R
  have := Fact.mk G.1
  refine ⟨D, Matrix.ext du, sp, fun I' J J' a b => ?_, fun j y ⟨d, a, a', h1, h2, z, q⟩ => ?_, fun y => ⟨(pb κ p _ _ D (Matrix.ext du)).2
    (fun δ z => Derivation.ext fun y => (sp κ (.id κ) δ.toLinearMap.toAddMonoidHom δ.leibniz y).trans (by simp [z])) y, ?_⟩,
    fun i a h' e' => ?_⟩
  · obtain ⟨M, hM⟩ := (Set.finite_range fun q : _ × _ => N q.1 (w470140 m V (I' q.2))).bddAbove
    let B := of fun i b => H ^ (M - N i (w470140 m V (I' b))) * g i (w470140 m V (I' b))
    have w747348 : ∀ i b, ι (H ^ M) * w840833 Θ θ.c0 i (ι (w470140 m V (I' b))) = ι (B i b) := fun i b => by
      rw [show B i b = _ * _ from rfl, map_mul, ← hg, ← mul_assoc, ← map_mul, pow_sub_mul_pow _ (hM ⟨(i, b), rfl⟩)]
    have j := ja T m m 1 1 .refl 1 1 .refl 1 1 can w621458 w621458 rfl rfl I I' _ w283628
    rw [v990159, map_one, map_one, one_mul, one_mul, ← a, ← b] at j
    have := congrArg r (ii (a₁ := J' * ((H ^ M) ^ (T.n + 1)) ^ T.k) (a₂ := J * B.det ^ T.k) (by
      rw [map_mul, map_mul, map_pow, map_pow, map_pow ι B.det, ι.map_det, show ι.mapMatrix B = ι (H ^ M) • of fun i b =>
        w840833 Θ θ.c0 i (ι (w470140 m V (I' b))) from Matrix.ext fun i b => (w747348 i b).symm, det_smul, Fintype.card_fin, mul_pow,
        show ι J' = _ from j, mul_assoc, mul_comm (_ ^ T.k)]; rfl))
    rw [map_mul, map_mul, map_pow, map_pow, map_pow r B.det, r.map_det, show r.mapMatrix B = r (H ^ M) • of fun i b =>
      D i (r (w470140 m V (I' b))) from Matrix.ext fun i b => (k _ _ _ _ (w747348 i b)).symm, det_smul, Fintype.card_fin, mul_pow,
      mul_comm (_ ^ T.k), ← mul_assoc] at this
    exact mul_right_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (n0 M))) this
  · have s := w245002 κ (.id κ) (.mk' (fun a => (v536558 r a).derivative.eval 1) fun a b => by simp) fun a b => by
      simp [w963110]; ring
    have s1 := s a
    have s2 := s a'
    simp only [AddMonoidHom.mk'_apply, w167463 h1, w167463 h2, w167463 (a := w470140 m V _) (m.w617143 _), Polynomial.derivative_monomial,
      Polynomial.eval_monomial, one_pow, mul_one, Nat.cast_one, RingHom.id_apply, ← q, Derivation.leibniz, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, mul_left_comm (r (w470140 m V _)), ← Finset.mul_sum, Nat.cast_add] at s1 s2
    exact mul_left_cancel₀ z (by linear_combination y * s2 - s1)
  · rintro ⟨y, rfl⟩ i
    simp
  obtain rfl : H = h' := Subtype.ext (e.trans e'.symm)
  refine ⟨_, _, map_pow r _ _ ▸ k _ _ _ _ (hg i a), fun x τ x0 t => ?_⟩
  obtain ⟨F, _, j, w828903⟩ : ∃ (F : Type) (_ : Field F) (j : v071449 T ℂ →+* F), Function.Injective j :=
    ⟨FractionRing (v071449 T ℂ), inferInstance, algebraMap _ _, IsFractionRing.injective _ _⟩
  let ψ := j.comp ((τ : T.R →+* v071449 T ℂ).comp (m.A V ⊤).subtype)
  have p0 : ∀ n, ψ (H ^ n) ≠ 0 := fun n => by
    rw [map_pow]
    exact pow_ne_zero n ((map_ne_zero_iff _ w828903).2 fun z => x0 (by
      rw [← t.1, show τ H.1 = 0 from z, map_zero]))
  have k' : ∀ a h' g', ι h' * w840833 Θ θ.c0 i (ι a) = ι g' → ψ h' * (ψ (g i a) / ψ (H ^ N i a)) = ψ g' := fun a h' g' e => by
    rw [← mul_div_assoc, div_eq_iff (p0 _), ← map_mul, ← map_mul]
    exact congrArg ψ (ii (by rw [map_mul, map_mul, ← hg, ← e]; ring))
  obtain ⟨M, q⟩ := @And.right _ _ (v514491 T m V p G c hc I F) (Module.compHom F ψ) (.mk' (fun a => j (pderiv i (τ a.1)) -
    ψ (g i a) / ψ (H ^ N i a)) fun a b => mul_left_cancel₀ (p0 (N i a + N i b)) (by
      rw [mul_sub, k' _ _ (H ^ N i b * g i a + H ^ N i a * g i b) (by simp only [map_add, map_mul, pow_add, ← hg]; ring)]
      have := p0 (N i a)
      have := p0 (N i b)
      simp only [map_add, map_mul, pow_add, Subring.coe_add]
      field_simp
      ring)) (fun a b => mul_left_cancel₀ (p0 (N i a + N i b)) (by
      change _ * (_ - _) = _ * (ψ a * (_ - _) + ψ b * (_ - _))
      rw [mul_sub, k' _ _ (a * H ^ N i a * g i b + b * H ^ N i b * g i a) (by
        simp only [map_add, map_mul, pow_add, ← hg, Derivation.leibniz, smul_eq_mul]; ring)]
      have := p0 (N i a)
      have := p0 (N i b)
      simp only [map_add, map_mul, pow_add, Subring.coe_mul, Derivation.leibniz, smul_eq_mul,
        show ∀ a : m.A V ⊤, j (τ a.1) = ψ a from fun _ => rfl]
      field_simp
      ring)) (by
      rintro ⟨_, q⟩ (⟨b, -, rfl⟩ | ⟨b, rfl⟩) <;> refine sub_eq_zero.2 (.trans ?_ (one_mul _)) <;> rw [← map_one ψ]
      · rw [k' _ 1 0 (by simp [ι, w511814, θ.cs, coeff_C])]
        simp [w033049]
      · refine .trans ?_ (k' _ 1 _ (w433190 i b)).symm
        refine (congrArg (fun F => j (pderiv i F)) (t.2 b)).trans ?_
        obtain rfl | n := eq_or_ne i b
        · simp only [w668773, if_true, map_one]
        · simp only [w668773, if_neg n, if_neg n.symm, map_zero]) a H e
  have := sub_eq_zero.1 ((mul_eq_zero.1 q).resolve_left (p0 M))
  rw [eq_div_iff (p0 _), map_pow, mul_comm] at this
  exact w828903 (by rw [map_mul, map_pow, w193957]; exact this)

end w581521.v169275.P
