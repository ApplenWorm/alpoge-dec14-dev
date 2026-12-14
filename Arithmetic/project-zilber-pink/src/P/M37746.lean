import P.M35072
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
open v011509 (v174850 w189449 w112899 w682062)
variable {g g' s s' : w427199 n R} {w w' : w189449 l}

theorem w071569 {R' : Type} [CommRing R'] (φ : R →+* R') (g : w427199 n R) (i) : φ.mapMatrix (g * ad H.L R (Pi.single i 1) - ad H.L R (g *ᵥ Pi.single i 1) * g) =
    φ.mapMatrix g * ad H.L R' (Pi.single i 1) - ad H.L R' (φ.mapMatrix g *ᵥ Pi.single i 1) * φ.mapMatrix g := by
  rw [map_sub, map_mul, map_mul, w689330, w689330]
  congr 2 <;> ext <;> simp [ad, Matrix.sum_apply]
theorem w791900 {R' : Type} [CommRing R'] (φ : R →+* R') (h : w954675 H.L g) : w954675 H.L (φ.mapMatrix g) :=
  w033987 fun i => sub_eq_zero.1 (by rw [← w071569, h, sub_self, map_zero])
theorem w026570 {R' : Type} [CommRing R'] (φ : R →+* R') (h : v174850 H w g) : v174850 H w (φ.mapMatrix g) := fun a b f => by simp [h a b f]
variable (H) in
structure w897359 (w : w189449 l) (g g' : w427199 n R) : Prop where
  inv : g * g' = 1
  hm : w954675 H.L g
  mon : v174850 H w g
  w225675 : ∀ a b k, H.wt b = Pi.single k 1 → H.wt a = w (H.wt b) → g a b = 1
theorem w897359.map {R' : Type} [CommRing R'] (φ : R →+* R') (h : w897359 H w g g') : w897359 H w (φ.mapMatrix g) (φ.mapMatrix g') :=
  ⟨by rw [← map_mul, h.inv, map_one], w791900 φ h.hm, w026570 φ h.mon, fun a b k p q => by simp [h.w225675 a b k p q]⟩
theorem w897359.v663963 {ι : Type} {A : ι → Type} [∀ i, CommRing (A i)] (φ : ∀ i, R →+* A i) (inj : ∀ a, (∀ i, φ i a = 0) → a = 0)
    (h : ∀ i, w897359 H w ((φ i).mapMatrix g) ((φ i).mapMatrix g')) : w897359 H w g g' :=
  have k : ∀ {M N : w427199 n R}, (∀ i, (φ i).mapMatrix (M - N) = 0) → M = N := fun e =>
    sub_eq_zero.1 (Matrix.ext fun a b => inj _ fun i => congrFun₂ (e i) a b)
  ⟨k fun i => by rw [map_sub, map_mul, (h i).inv, map_one, sub_self], w033987 fun j => k fun i => by rw [w071569, (h i).hm, sub_self],
    fun a b f => inj _ fun i => (h i).mon a b f, fun a b k p q => sub_eq_zero.1 (inj _ fun i => by
      rw [map_sub, map_one, sub_eq_zero]; exact (h i).w225675 a b k p q)⟩
theorem w897359.v584265 (δ : w112899 H R) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) (h : w897359 H w g g') (h' : w897359 H w s s') : g = s ∧ g' = s' := by
  obtain ⟨u, -, e⟩ := v011509.w468405.1 (δ.tor (A := ⊤) ((h.hm.v308409 h.inv).mul h'.hm) (v011509.w962140 (mul_eq_one_comm.1 h.inv) h'.inv)
    (h'.mon.v156606 (h.mon.v308409 h.inv)) fun _ => trivial)
  replace e : s = g * v011509.w150603 H u := by rw [← e, ← mul_assoc, h.inv, one_mul]
  obtain rfl : u = 1 := funext fun k => Units.ext (by
    obtain ⟨b, hb⟩ := δ.w739279.base.1 k
    obtain ⟨a, ha⟩ := hw b
    have := h'.w225675 a b k hb ha
    rwa [e, v011509.w150603, mul_diagonal, h.w225675 a b k hb ha, one_mul, hb, v011509.w408466] at this)
  rw [v011509.w241829, mul_one] at e
  exact ⟨e.symm, right_inv_eq_right_inv h.inv (e ▸ h'.inv)⟩
variable (H) in
def w858046 (w : w189449 l) : Prop := (∀ b, ∃ a, H.wt a = w (H.wt b)) ∧ (∀ b, ∃ a, H.wt a = w.symm (H.wt b)) ∧ ∀ v, w v ⬝ᵥ 1 = v ⬝ᵥ 1
theorem Std.w998848 (σ : Std H) : {w | w858046 H w}.Finite :=
  Set.Finite.of_injOn (f := fun (w : w189449 l) b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt}) (fun _ h => h.1)
    (fun _ _ _ _ e => σ.w973791 (congrFun e)) (Set.Finite.pi' fun _ => Set.finite_range _)
theorem Std.w471465 (σ : Std H) (h1 : ∀ b, ∃ a, H.wt a = w (H.wt b)) (h2 : ∀ b, ∃ a, H.wt a = w.symm (H.wt b))
    (h : ∀ v, v010796 H 1 ⊤ v → 0 ≤ w v ⬝ᵥ 1) : w858046 H w := by
  have r := v011509.w546576 (Λ := ⊤) σ
  have p : ∀ k, v010796 H 1 ⊤ (Pi.single k 1) := fun k => ⟨σ.base.1 k, trivial, by simp⟩
  have q : ∀ {w : w189449 l}, (∀ v, v010796 H 1 ⊤ v → v010796 H 1 ⊤ (w v)) → ∀ v, v010796 H 1 ⊤ v → v ⬝ᵥ 1 ≤ w v ⬝ᵥ 1 := fun {w} h v a => by
    obtain ⟨b, rfl⟩ := a.1
    have z := (σ.base.2 b).resolve_right fun c => a.2.2.not_ge (Finset.sum_nonpos fun k _ => by simpa using c k)
    conv_rhs => rw [pi_eq_sum_univ' (H.wt b), map_sum, sum_dotProduct]
    exact Finset.sum_le_sum fun k _ => by
      rw [map_zsmul, smul_dotProduct]; exact mul_le_mul_of_nonneg_left (h _ (p k)).2.2 (z k)
  have a1 : ∀ v, v010796 H 1 ⊤ v → v010796 H 1 ⊤ (w v) := fun v a => by
    obtain ⟨b, rfl⟩ := a.1
    exact (σ.w881442 r (h1 b) trivial ((map_ne_zero_iff w w.injective).2 a.v164908)).resolve_right fun c => (h _ a).not_gt (by simpa using c.2.2)
  have a2 : ∀ v, v010796 H 1 ⊤ v → v010796 H 1 ⊤ (w.symm v) := fun v a => by
    obtain ⟨b, rfl⟩ := a.1
    exact (σ.w881442 r (h2 b) trivial ((map_ne_zero_iff _ w.symm.injective).2 a.v164908)).resolve_right fun c => a.v560486 (by simpa using a1 _ c)
  refine ⟨h1, h2, fun v => ?_⟩
  rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_zsmul, smul_dotProduct, smul_dotProduct, le_antisymm (q a1 _ (p k)) (by simpa using q a2 _ (a1 _ (p k)))]
theorem w467540 [Nontrivial R] (h : v174850 H w g) (e : g * g' = 1) (b) : ∃ a, H.wt a = w (H.wt b) :=
  (v011509.w463425 e b).imp fun a f => not_not.1 (mt (h a b) f)
theorem w753623.w610807 {k : Type} [Field k] {g g' : w427199 n k} (γ : w753623 H k) (δ : w112899 H k) (μ : w141995 H k) (hm : w954675 H.L g) (e : g * g' = 1) :
    ∃ w, w858046 H w ∧ ∃ s s', w897359 H w s s' ∧ s' * g ∈ G H ⊤ ⊤ := by
  obtain ⟨u, u1, v, v1, w, h⟩ := γ.w826318 (Λ := ⊤) μ (v011509.w546576 γ.w739279) hm e (fun _ _ _ a => (a trivial).elim)
    (w992252.2 fun _ _ _ a => (a trivial).elim)
  obtain ⟨ω, w802905, w538570⟩ := γ.w739279.w351015 ⊤ 1 fun k => w (Pi.single k 1) ⬝ᵥ 1
  obtain ⟨s, s1, w', s2, rfl⟩ := γ.w413819 w802905
  obtain ⟨u', w780697, w991243, -⟩ := γ.w086024 (w828747 u1)
  obtain ⟨r, -, r2, -⟩ := γ.w086024 (mul_mem (w828747 v1) s1)
  have h1 := h.mul s2
  have e1 := v011509.w962140 (v011509.w962140 w991243 e) r2
  rw [← mul_assoc (u * g)] at e1
  choose b hb using γ.w739279.base.1
  choose a ha using fun j => v011509.w463425 e1 (b j)
  obtain ⟨z, hz⟩ : ∃ z : Fin l → kˣ, ∀ j, (u * g * v * s) (a j) (b j) * z j = 1 :=
    ⟨fun j => (Units.mk0 _ (ha j))⁻¹, fun j => mul_inv_cancel₀ (ha j)⟩
  have t1 := mul_mem (mul_mem (w828747 v1) s1) (w202949 (v011509.w954821 z))
  obtain ⟨t, t2, w823203, -⟩ := γ.w086024 t1
  have h2 : v174850 H (w'.trans w) _ := h1.mul (v011509.w115973 (v011509.w954821 z))
  have e2 := v011509.w962140 (v011509.w962140 w991243 e) w823203
  have w066881 := ((γ.w484050 (w828747 u1)).1.mul hm).mul (γ.w484050 t1).1
  rw [← mul_assoc (u * g), ← mul_assoc (u * g)] at e2 w066881
  have w838305 := w467540 (h2.v308409 e2) (mul_eq_one_comm.1 e2)
  refine ⟨_, γ.w739279.w471465 (w467540 h1 e1) w838305 fun y p => (w538570 y p).trans_eq ?_, _, _, ⟨e2, w066881, h2, fun i j c p q => ?_⟩, ?_⟩
  · show w' y ⬝ᵥ _ = w (w' y) ⬝ᵥ 1
    conv_rhs => rw [pi_eq_sum_univ' (w' y), map_sum, sum_dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, smul_dotProduct, smul_eq_mul]
  · have w271445 : H.wt j ≠ 0 := by simp [p]
    obtain rfl := H.one j (b c)      (p.trans (hb c).symm) w271445
    obtain rfl : a c = i := by_contra fun f => ha c (h1.v345744 w271445 q _ f)
    rw [v011509.w150603, mul_diagonal, p, v011509.w408466, hz]
  · have := mul_mem (w847576 δ (w066881.v308409 e2) (mul_eq_one_comm.1 e2) (h2.v308409 e2) w838305 (fun _ _ => AddSubgroup.mem_top _) w780697) t2
    rwa [mul_assoc (u * g), mul_assoc (u * g), mul_assoc, mul_assoc (u * g), w823203, mul_one, mul_assoc, ← mul_assoc u', mul_eq_one_comm.1 w991243,
      one_mul] at this

open TensorProduct in
theorem Std.w911475 (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) {K : Type} [Field K] [CharZero K] {t t' : w427199 n K} (s : w897359 H w t t') :
    ∃ g g' : w427199 n ℚ, w897359 H w g g' := by
  obtain ⟨c, hc⟩ := v011509.w321958 σ
  obtain ⟨e1, e2⟩ := w897359.v584265 ((hc c le_rfl ℚ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit).map (algebraMap ℚ (K ⊗[ℚ] K))) hw
    (s.map Algebra.TensorProduct.includeLeftRingHom) (s.map (Algebra.TensorProduct.includeRight (R := ℚ)).toRingHom)
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  have q : ∀ a : K, a ⊗ₜ[ℚ] (1 : K) = 1 ⊗ₜ a → algebraMap ℚ K (f a) = a := fun a e => by
    simpa [show f 1 = 1 by simpa using LinearMap.congr_fun hf 1, Algebra.smul_def] using
      congrArg (fun z => TensorProduct.lid ℚ K (f.rTensor K z)) e
  refine ⟨t.map f, t'.map f, w897359.v663963 (fun _ : Unit => algebraMap ℚ K) (fun a e => (map_eq_zero _).1 (e ())) fun _ => ?_⟩
  rwa [show (algebraMap ℚ K).mapMatrix (t.map f) = t from Matrix.ext fun a b => q _ (congrFun₂ e1 a b),
    show (algebraMap ℚ K).mapMatrix (t'.map f) = t' from Matrix.ext fun a b => q _ (congrFun₂ e2 a b)]
theorem Std.w768470 (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b))
    (h : ∀ c : ℕ, ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : w427199 n k, w897359 H w g g') : ∃ g g' : w427199 n ℚ, w897359 H w g g' := by
  choose k inst u g g' h using h
  obtain ⟨p, hp, -, d⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal (∀ c, k c)) ((nonZeroDivisors ℤ).map (Int.castRingHom _))
    (Set.disjoint_left.2 (by
      rintro _ a ⟨z, b, rfl⟩
      exact (w841299 (u z.natAbs) (nonZeroDivisors.ne_zero b) le_rfl).ne_zero (congrFun (Ideal.mem_bot.1 a) _)))
  let K := FractionRing ((∀ c, k c) ⧸ p)
  let φ := (algebraMap _ K).comp (Ideal.Quotient.mk p)
  have : CharZero K := charZero_of_inj_zero fun z e => by_contra fun f => Set.disjoint_left.1 d (Ideal.Quotient.eq_zero_iff_mem.1
    (IsFractionRing.to_map_eq_zero_iff.1 ((map_natCast φ z).trans e))) ⟨z, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast f), map_natCast _ z⟩
  exact σ.w911475 hw ((w897359.v663963 (g := of fun a b c => g c a b) (g' := of fun a b c => g' c a b) (Pi.evalRingHom k) (fun _ => funext) h).map φ)
def v081207 (r : R) (δ : w427199 n ℤ) : w427199 n R := r • δ.map (Int.cast : ℤ → R)
theorem w440529 {R' : Type} [CommRing R'] (φ : R →+* R') (r : R) (δ : w427199 n ℤ) : φ.mapMatrix (v081207 r δ) = v081207 (φ r) δ := by
  ext; simp [v081207]
theorem w897359.w946033 {N : ℤ} {δ δ' : w427199 n ℤ} (w314287 : N ≠ 0) (h : w897359 H w (v081207 (N : ℚ)⁻¹ δ) (v081207 (N : ℚ)⁻¹ δ')) {r : R} (e : N * r = 1) :
    w897359 H w (v081207 r δ) (v081207 r δ') := by
  have k : ∀ {R : Type} [CommRing R] {r : R}, N * r = 1 → ∃ φ : Localization.Away N →+* R, φ (IsLocalization.Away.invSelf N) = r :=
    fun {R} _ r e => ⟨IsLocalization.Away.lift N (g := Int.castRingHom R) (IsUnit.of_mul_eq_one r e), (IsUnit.of_mul_eq_one r e).mul_left_cancel (by
      rw [e, ← map_intCast (IsLocalization.Away.lift (S := Localization.Away N) N (g := Int.castRingHom R) (IsUnit.of_mul_eq_one r e)), ← map_mul,
        ← eq_intCast (algebraMap ℤ (Localization.Away N)), IsLocalization.Away.mul_invSelf, map_one])⟩
  obtain ⟨φ, rfl⟩ := k e
  obtain ⟨ψ, f⟩ := k (mul_inv_cancel₀ (Int.cast_ne_zero.2 w314287 : (N : ℚ) ≠ 0))
  rw [← w440529, ← w440529]
  refine (w897359.v663963 (fun _ : Unit => ψ) (fun a z => ?_) fun _ => by rwa [w440529, w440529, f]).map φ
  obtain ⟨⟨b, t⟩, q⟩ := IsLocalization.surj (Submonoid.powers N) a
  have := congrArg ψ q
  rw [map_mul, z (), zero_mul, eq_intCast, map_intCast, eq_comm, Int.cast_eq_zero] at this
  exact (IsLocalization.map_units _ t).mul_left_eq_zero.1 (q.trans (by rw [this, map_zero]))
theorem Std.w524655 (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) : ∃ c₀, ∀ c : ℕ, c₀ ≤ c → ∃ δ δ' : w427199 n ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : w427199 n k, w897359 H w g g') →
      ∀ (R : Type) [CommRing R] (r : R), c.factorial * r = 1 → w897359 H w (v081207 r δ) (v081207 r δ') := by
  by_cases h : ∃ g g' : w427199 n ℚ, w897359 H w g g'
  · obtain ⟨g, g', h⟩ := h
    obtain ⟨c₀, hc⟩ := Finite.exists_le fun p : Fin n × Fin n => (g p.1 p.2).den + (g' p.1 p.2).den
    refine ⟨c₀, fun c e => ?_⟩
    have k : ∀ g : w427199 n ℚ, (∀ a b, (g a b).den ≤ c) → ∃ δ, v081207 ((c.factorial : ℤ) : ℚ)⁻¹ δ = g := fun g p => by
      choose z hz using fun a b => Nat.dvd_factorial (g a b).den_pos (p a b)
      refine ⟨of fun a b => (g a b).num * z a b, Matrix.ext fun a b => ?_⟩
      show _ * (((g a b).num * z a b : ℤ) : ℚ) = _
      rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast c.factorial_ne_zero), hz a b]
      push_cast
      rw [mul_right_comm, Rat.den_mul_eq_num]
    obtain ⟨δ, rfl⟩ := k g fun a b => (le_of_add_le_left (hc (a, b))).trans e
    obtain ⟨δ', rfl⟩ := k g' fun a b => (le_of_add_le_right (hc (a, b))).trans e
    exact ⟨δ, δ', fun _ R _ r f => h.w946033 (by exact_mod_cast c.factorial_ne_zero) (by exact_mod_cast f)⟩
  · obtain ⟨c₀, hc⟩ := not_forall.1 (mt (σ.w768470 hw) h)
    exact ⟨c₀, fun c e => ⟨0, 0, fun ⟨k, i, u, s⟩ =>
      (hc ⟨k, i, isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial e)) u, s⟩).elim⟩⟩

theorem w337615 : w781405 := fun n l H σ => by
  obtain ⟨c1, c0, h1⟩ := σ.w858857
  obtain ⟨c2, h2⟩ := w427502 (H := H)
  have := σ.w998848.to_subtype
  choose w915672 D D' hD using fun w : {w | w858046 H w} => σ.w524655 w.2.1
  obtain ⟨w905775, h4⟩ := Finite.exists_le w915672
  obtain ⟨c, e1, e2, w694113⟩ : ∃ c, c1 ≤ c ∧ c2 ≤ c ∧ ∀ w, w915672 w ≤ c := ⟨c1 + c2 + w905775, by omega, by omega, fun w => (h4 w).trans le_add_self⟩
  refine ⟨c, c0.trans_le e1, fun _ => ⟨((Set.toFinite {w : {w | w858046 H w} | ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧
    ∃ g g' : w427199 n k, w897359 H w.1 g g'}).image fun w => D w c (w694113 w)).toFinset, ?_, fun R _ _ ok g => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset]
    rintro _ ⟨w, a, rfl⟩ i j f
    have z : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast c.factorial_ne_zero
    rw [← w.2.2.2 (H.wt j), not_not.1 (mt ((hD w c (w694113 w) a ℚ _ (mul_inv_cancel₀ z)).mon i j) (by simpa [v081207, z] using f))]
  simp only [Set.Finite.mem_toFinset]
  obtain ⟨γ, δ⟩ := h1 c e1 R ok.unit'
  obtain ⟨r, hr⟩ := ok.unit'.exists_right_inv
  have q : ∀ (d : w427199 n ℤ) k, (c.factorial : R) • g = d.map (Int.cast : ℤ → R) * k ↔ g = v081207 r d * k := fun d k => by
    rw [v081207, smul_mul_assoc]
    exact ⟨fun e => by rw [← e, smul_smul, mul_comm, hr, one_smul], fun e => by rw [e, smul_smul, hr, one_smul]⟩
  simp only [q, w749008 γ.two]
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro ⟨_, ⟨⟨w, a, rfl⟩, k, b, rfl⟩, -⟩
    have s := hD w c (w694113 w) a R r hr
    exact ⟨(IsUnit.of_mul_eq_one _ s.inv).mul (γ.w667625 b).1, s.hm.mul (γ.w667625 b).2⟩
  let φ := IsLocalRing.residue R
  have u : IsUnit (c.factorial : IsLocalRing.ResidueField R) := map_natCast φ _ ▸ ok.unit'.map φ
  obtain ⟨g', e⟩ := h.1.exists_right_inv
  obtain ⟨w, w247127, s, s', s1, s2⟩ := (γ.map φ).w610807 (δ.map φ) (h2 c e2 _ u) (w791900 φ h.2) (by rw [← map_mul, e, map_one])
  have t := hD ⟨w, w247127⟩ c (w694113 _) ⟨_, _, u, _, _, s1⟩ R r hr
  have w456038 := γ.lift (Λ := ⊤) δ φ IsLocalRing.residue_surjective ((t.hm.v308409 t.inv).mul h.2) (v011509.w962140 (mul_eq_one_comm.1 t.inv) e)
    (fun _ _ a => (a trivial).elim) (fun _ _ a => (a trivial).elim) (by rwa [map_mul, ← (w897359.v584265 (δ.map φ) w247127.1 s1 (t.map φ)).2])
  refine ⟨_, ⟨⟨⟨w, w247127⟩, ⟨_, _, u, _, _, s1⟩, rfl⟩, _, w456038, by rw [← mul_assoc, t.inv, one_mul]⟩, ?_⟩
  rintro _ ⟨⟨⟨v, v1⟩, a, rfl⟩, k, b, rfl⟩
  obtain ⟨k', w747348, w583709, -⟩ := γ.w086024 b
  have w475049 := mul_mem w456038 w747348
  rw [mul_assoc, mul_assoc, w583709, mul_one] at w475049
  have w303567 := (γ.map φ).w362006 (δ.map φ) (w558780 φ γ.two w475049) (w026570 φ ((t.mon.v308409 t.inv).mul (hD _ c (w694113 _) a R r hr).mon))
  obtain rfl : v = w := AddEquiv.ext fun y => w.symm_apply_eq.1 (LinearMap.congr_fun (σ.w464368 (v011509.w546576 σ) w303567 fun z p =>
    ⟨(σ.w026641 w303567).1 z p.1, trivial, p.2.2.trans_eq ((v1.2.2 z).symm.trans ((congrArg (· ⬝ᵥ 1) (w.apply_symm_apply _)).symm.trans (w247127.2.2 _)))⟩) y)
  rfl

end w581521.w476069
