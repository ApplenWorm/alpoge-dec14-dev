import P.M63097
import P.M59265
import P.M41786

set_option autoImplicit false
noncomputable section
namespace w581521.E.w590302
open Matrix Filter Topology IsUltrametricDist w581521.L
open w692049 (w277309 w962158 Eqv)
variable {n : ℕ} {L : w148367 n} {l : ℕ}

theorem w600122 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (x : w295602 n R) :
    f.mapMatrix (ad L R x) = ad L R' fun i => f (x i) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem w367697 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') : f.mapMatrix (w825663 L R) = w825663 L R' := by
  ext p q; simp [w825663]
theorem w101144 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (A : w427199 n R) (x : w295602 n R) :
    (f.mapMatrix A *ᵥ fun i => f (x i)) = fun i => f ((A *ᵥ x) i) := by
  ext p; simp [mulVec, dotProduct]

theorem w864904 {y : w295602 n ℝ} (h : y ∈ w715738 L) : ∀ᶠ t in 𝓝 y, (-(w825663 L ℝ * w178655 L t)).PosDef := by
  have c0 : Continuous (ad L ℝ) := (w447472 L ℝ).continuous_on_pi
  have c1 : Continuous fun z : w295602 n ℝ × w295602 n ℝ => z.2 ⬝ᵥ (-(w825663 L ℝ * w178655 L z.1)) *ᵥ z.2 :=
    continuous_snd.dotProduct ((continuous_const.mul (continuous_const.add
      (((c0.comp continuous_fst).pow 2).const_smul (2 : ℝ)))).neg.matrix_mulVec continuous_snd)
  filter_upwards [(isCompact_sphere (0 : w295602 n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun t x => 0 < x ⬝ᵥ (-(w825663 L ℝ * w178655 L t)) *ᵥ x) fun x hx => (c1.tendsto (y, x)).eventually (lt_mem_nhds (by
      simpa [w178655] using h.2.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)))] with t ht
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x x0 => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, w804354, w178655, transpose_add,
      transpose_one, transpose_smul, pow_two, transpose_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, w003932,
      mul_neg, ← mul_assoc, w003932, neg_mul, neg_neg, mul_assoc, one_mul, mul_one]
  · have p := norm_pos_iff.2 x0
    have := ht (‖x‖⁻¹ • x) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    simpa using w620018 (w620018 this (inv_pos.2 p)) (inv_pos.2 p)
where w620018 {a b : ℝ} (h : 0 < a * b) (h' : 0 < a) : 0 < b := (mul_pos_iff_of_pos_left h').1 h

theorem w602997 {A B : w427199 n ℚ} (h : ∀ x, A *ᵥ x = 0 → B *ᵥ x = 0) : ∃ C, B = C * A := by
  obtain ⟨g, hg⟩ := A.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨G, hG⟩ := g.exists_extend
  refine ⟨B * LinearMap.toMatrix' G, w307637 fun u x => ?_⟩
  have e1 : G (A *ᵥ x) = g ⟨_, x, rfl⟩ := LinearMap.congr_fun hG ⟨_, x, rfl⟩
  have e2 : A *ᵥ g ⟨_, x, rfl⟩ = A *ᵥ x := congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, x, rfl⟩)
  have w694113 := h (x - g ⟨_, x, rfl⟩) (by rw [mulVec_sub, e2, sub_self])
  rw [mulVec_sub, sub_eq_zero] at w694113
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, e1, w694113]

theorem w494090 {R : Type} [CommRing R] {S : Subring R} {A : w427199 n R} (h : w231743 S A) (k : ℕ) : w231743 S (A ^ k) := by
  induction k with
  | zero => intro i j; rw [pow_zero, one_apply]; split_ifs; exacts [S.one_mem, S.zero_mem]
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem w373337 {τ : w427199 n ℚ} (h : w231743 (w447730 l) τ) : ∀ᶠ j : ℕ in atTop, ∃ A, v930430 ℚ A = ((l ^ j : ℕ) : ℚ) • τ := by
  have k : ∀ᶠ j : ℕ in atTop, ∀ a b, ∃ z : ℤ, (z : ℚ) = (l : ℚ) ^ j * τ a b := eventually_all.2 fun a => eventually_all.2 fun b => by
    obtain ⟨j, z, e⟩ := h a b
    refine eventually_atTop.2 ⟨j, fun j' hj => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact ⟨l ^ d * z, by push_cast; rw [← e]; ring⟩
  filter_upwards [k] with j hj
  choose A hA using hj
  exact ⟨of A, Matrix.ext fun a b => by simpa using hA a b⟩

theorem w894199 (w702372 : 0 < l) {τ τ' : w427199 n ℚ} (i : τ * τ' = 1) (h : w231743 (w447730 l) τ) (h' : w231743 (w447730 l) τ') : ∃ j, w962158 (l ^ j) τ := by
  obtain ⟨j, ⟨A, a⟩, B, b⟩ := ((w373337 h).and (w373337 h')).exists
  exact ⟨j, by positivity, det_ne_zero_of_right_inverse i, A, B, a, by rw [inv_eq_right_inv i]; exact b⟩

theorem w032868 {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {τ τ' : w427199 n ℚ} (i : τ * τ' = 1) (h : w231743 (w447730 l) τ) (h' : w231743 (w447730 l) τ') :
    ∃ m, 0 < m ∧ Eqv l M (τ ^ m) 1 := by
  obtain ⟨j, ⟨A, a⟩, B, b⟩ := ((w373337 h).and (w373337 h')).exists
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨E, hE⟩ : ∃ E : w427199 n ℤ, E = ((l ^ j : ℕ) : ℤ) • 1 := ⟨_, rfl⟩
  have e0 : ∀ (R : Type) [CommRing R], v930430 R E = ((l ^ j : ℕ) : R) • 1 := fun R _ => by rw [hE, w669053, map_one, Int.cast_natCast]
  have e1 : A * B = E * E := Matrix.map_injective (Int.cast_injective (α := ℚ)) (show v930430 ℚ _ = v930430 ℚ _ by
    rw [map_mul, map_mul, a, b, e0, smul_mul_smul_comm, smul_mul_smul_comm, i, one_mul])
  have w087680 : IsUnit (v930430 (ZMod M) E) := by
    rw [e0, ← Algebra.algebraMap_eq_smul_one]
    exact ((ZMod.isUnit_iff_coprime _ M).2 (c.symm.pow_left j)).map _
  have w871664 : IsUnit (v930430 (ZMod M) A) := by
    have := w087680.mul w087680
    rw [← map_mul, ← e1, map_mul, isUnit_iff_isUnit_det, det_mul] at this
    exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left this)
  have w857491 : ∀ X : w427199 n (ZMod M), IsUnit X → X ^ Nat.card (w427199 n (ZMod M))ˣ = 1 := by
    rintro _ ⟨u, rfl⟩
    rw [← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one]
  refine ⟨Nat.card (w427199 n (ZMod M))ˣ, Nat.card_pos, ?_⟩
  generalize Nat.card (w427199 n (ZMod M))ˣ = m at w857491
  have e2 : v930430 (ZMod M) (A ^ m - E ^ m) = 0 := by rw [map_sub, map_pow, map_pow, w857491 _ w871664, w857491 _ w087680, sub_self]
  choose C hC using fun p q => (ZMod.intCast_zmod_eq_zero_iff_dvd ((A ^ m - E ^ m) p q) M).1 (congrFun (congrFun e2 p) q)
  have w694113 := congrArg (v930430 ℚ) (show A ^ m - E ^ m = (M : ℤ) • (of C : w427199 n ℤ) from Matrix.ext hC)
  rw [map_sub, map_pow, map_pow, a, e0, w669053, smul_pow, smul_pow, one_pow, ← smul_sub, Nat.cast_pow, ← pow_mul,
    Int.cast_natCast] at w694113
  exact ⟨_, _, w694113⟩

variable [Fact l.Prime]

theorem w788783 {y : w295602 n ℝ} {a : w295602 n ℚ_[l]} {U : Set (w295602 n ℝ)} {V : Set (w295602 n ℚ_[l])} (hU : U ∈ 𝓝 y) (hV : V ∈ 𝓝 a) :
    ∃ t : w295602 n ℚ, (fun i => (t i : ℝ)) ∈ U ∧ (fun i => (t i : ℚ_[l])) ∈ V := by
  have d1 : DenseRange fun (t : w295602 n ℚ) i => (t i : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  have d2 : DenseRange fun (t : w295602 n ℚ) i => (t i : ℚ_[l]) := DenseRange.piMap fun _ => Padic.denseRange_ratCast l
  obtain ⟨t₁, m₁⟩ := d1.mem_nhds (interior_mem_nhds.2 hU)
  obtain ⟨t₂, m₂⟩ := d2.mem_nhds (interior_mem_nhds.2 hV)
  have r : Tendsto (fun k : ℕ => (1 + (l : ℝ) ^ k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : l.Prime).one_lt)))
  have r' : Tendsto (fun k : ℕ => (1 + (l : ℚ_[l]) ^ k)⁻¹) atTop (𝓝 1) := by
    simpa using ((w978236 (l := l)).const_add 1).inv₀ (by simp)
  have w456038 : Tendsto (fun (k : ℕ) i => ((t₁ i + (1 + (l : ℚ) ^ k)⁻¹ * (t₂ i - t₁ i) : ℚ) : ℝ)) atTop (𝓝 fun i => (t₁ i : ℝ)) :=
    tendsto_pi_nhds.2 fun i => by simpa using (r.mul_const ((t₂ i : ℝ) - t₁ i)).const_add (t₁ i : ℝ)
  have w475049 : Tendsto (fun (k : ℕ) i => ((t₁ i + (1 + (l : ℚ) ^ k)⁻¹ * (t₂ i - t₁ i) : ℚ) : ℚ_[l])) atTop
      (𝓝 fun i => (t₂ i : ℚ_[l])) :=
    tendsto_pi_nhds.2 fun i => by simpa using (r'.mul_const ((t₂ i : ℚ_[l]) - t₁ i)).const_add (t₁ i : ℚ_[l])
  obtain ⟨k, h1, h2⟩ := ((w456038.eventually (mem_interior_iff_mem_nhds.1 m₁)).and (w475049.eventually (mem_interior_iff_mem_nhds.1 m₂))).exists
  exact ⟨_, h1, h2⟩

theorem tor {J : w295602 n ℝ} (w513829 : J ∈ w715738 L) {w : w427199 n ℚ_[l]} {t : w295602 n ℚ_[l]} (a : w954675 L w) (d : ‖w - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2)
    (f : w *ᵥ t = t) : ∃ y, ad L ℚ_[l] t *ᵥ y = 0 ∧ (∀ z, ad L ℚ_[l] y *ᵥ z = 0 → w *ᵥ z = z) ∧
      ∀ s, w954675 L s → s *ᵥ y = y → w * s = s * w := by
  obtain ⟨b, X, a1, a2, a3⟩ := w553964 (l := l) d
  obtain ⟨y, rfl⟩ := w541783.w107538 w513829 X _ b (fun k => ⟨pow_ne_zero k w702372, by rw [a1]; exact w011938 a _⟩) w978236 a2
  refine ⟨y, ?_, fun z hz => ?_, fun s hs e => w070838 d a1 a2 (by rw [hs y, e])⟩
  · have k : ∀ k, b k * (of fun i _ => t i : w427199 n ℚ_[l]) = 0 := fun k => by
      have := w786718 f (l ^ k)
      rw [← a1, add_mulVec, one_mulVec, add_eq_left, smul_mulVec, smul_eq_zero_iff_right (pow_ne_zero k w702372)] at this
      exact Matrix.ext fun i _ => congrFun this i
    have := tendsto_nhds_unique (a2.mul_const (of fun i _ => t i)) (tendsto_const_nhds.congr fun i => (k i).symm)
    rw [w605519, neg_eq_zero]
    exact funext fun i => congrFun (congrFun this i) i
  · have e1 := a3 (of fun i _ => z i) (Matrix.ext fun i _ => congrFun hz i)
    have e2 : (w - 1) *ᵥ z = 0 := funext fun i => congrFun (congrFun e1 i) i
    rwa [sub_mulVec, one_mulVec, sub_eq_zero] at e2

theorem w099884 (D : w063846) (mk : w167885 D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {t : w295602 D.n ℚ} {x : w295602 D.n ℝ} (hx : x ∈ D.X)
    (w370229 : (ad D.L ℝ fun i => (t i : ℝ)) *ᵥ x = 0) (pd : (-(w825663 D.L ℝ * w178655 D.L fun i => (t i : ℝ))).PosDef)
    {s s' : w427199 D.n ℚ_[l]} (i : s * s' = 1) (a : w954675 D.L s) (h : ∀ z, (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → s *ᵥ z = z ∧
      ∀ z', (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z' = 0 → ad D.L ℚ_[l] z *ᵥ z' = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ w265173 D l M, ∃ (j : ℕ) (w : w427199 D.n ℚ_[l]), 0 < j ∧ W.w039537 τ x = x ∧ w954675 D.L w ∧ ‖w - 1‖ < ε ∧ v734540 τ = s ^ j * w ∧
      s * w = w * s := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose T hT using hd
  replace d0 := nonZeroDivisors.ne_zero d0
  have w568198 : ∀ (K : Type) [Field K] [CharZero K], (fun i => (T i : K)) = (d : K) • fun i => (t i : K) := fun K _ _ =>
    funext fun i => by simpa using congrArg (Rat.cast : ℚ → K) (hT i)
  have w876792 : ∀ (K : Type) [Field K] [CharZero K], v930430 K (-(w825663 D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2))) =
      ((d : K) * d) • -(w825663 D.L K * w178655 D.L fun i => (t i : K)) := fun K _ _ => by
    have := w600122 (L := D.L) (Int.castRingHom K) T
    simp only [eq_intCast] at this
    rw [map_neg, map_mul, map_add, w669053, w669053, map_one, map_pow, w367697, this, w568198, w758509, w178655, smul_pow]
    simp only [mul_add, mul_smul_comm]
    push_cast
    module
  have st := (h _ (w567354 _)).1
  have i' := mul_eq_one_comm.1 i
  have p2 : 0 < ‖(l : ℚ_[l])‖ ^ 2 := pow_pos w575353 2
  obtain ⟨τ, τ', k, j, w, w271445, w136914, w617143, w020316, w698502, w523274, w080424, w784294⟩ := v537254 (l := l) mk
    (Q := -(w825663 D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2)))
    (by rw [w876792]; exact pd.smul (mul_self_pos.2 (Int.cast_ne_zero.2 d0))) T i' a (by rw [w568198, mulVec_smul, st]) (by
      have e1 := w954675.w178655 (y := fun i => (t i : ℚ_[l])) a i
      rw [st] at e1
      rw [w876792, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul]
      conv_lhs => rw [e1]
      rw [mul_assoc, mul_assoc, mul_assoc, i', mul_one, ← mul_assoc, ← mul_assoc, a.w825663 i]) (lt_min e p2)
  have w496643 : (s' *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    conv_lhs => rw [← st, mulVec_mulVec, i', one_mulVec]
  have w829318 : τ *ᵥ t = t := by
    rw [w568198, mulVec_smul] at w523274
    exact smul_right_injective _ (Int.cast_ne_zero.2 d0) w523274
  have w195204 : (v083616 ℚ_[l] τ *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    have := w101144 (Rat.castHom ℚ_[l]) τ t
    rwa [w829318] at this
  have w661122 : w954675 D.L w := w784294 ▸ ((w011938 (a.v308409 i) _).mul (w473014 _ w698502)).mul (w011938 a _)
  obtain ⟨y, w223984, y2, w501625⟩ := tor D.mem w661122 (w080424.trans_le (min_le_right _ _)).le (t := fun i => (t i : ℚ_[l])) (by
    rw [w784294, ← mulVec_mulVec, ← mulVec_mulVec, w786718 st, w195204, w786718 w496643])
  have cm : Commute s w := (w501625 s a (h y w223984).1).symm
  have w353366 : v083616 ℚ_[l] τ = s ^ j * w := by
    have e1 : s ^ (k + j) * w * s' ^ k = v083616 ℚ_[l] τ := by
      rw [w784294, ← mul_assoc, ← mul_assoc, pow_mul_pow_eq_one _ i, one_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
    rw [← e1, add_comm, pow_add, mul_assoc (s ^ j), (cm.pow_left k).eq, ← mul_assoc, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
  obtain ⟨C, hC⟩ := w602997 (A := ad D.L ℚ t) (B := τ - 1) fun z hz => by
    have w456038 := w101144 (Rat.castHom ℚ_[l]) (ad D.L ℚ t) z
    rw [hz, w600122] at w456038
    replace w456038 : ((ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ fun i => (z i : ℚ_[l])) = 0 := w456038.trans (funext fun _ => map_zero _)
    have w475049 : (v083616 ℚ_[l] τ *ᵥ fun i => (z i : ℚ_[l])) = _ := w101144 (Rat.castHom ℚ_[l]) τ z
    rw [w353366, ← mulVec_mulVec, y2 _ ((h y w223984).2 _ w456038), w786718 (h _ w456038).1] at w475049
    rw [sub_mulVec, one_mulVec, sub_eq_zero]
    exact funext fun i => (Rat.castHom ℚ_[l]).injective (congrFun w475049 i).symm
  have w796490 : v083616 ℝ τ *ᵥ x = x := by
    have := congrArg (fun A => v083616 ℝ A *ᵥ x) hC
    simp only [map_sub, map_mul, map_one, w600122, ← mulVec_mulVec, sub_mulVec, one_mulVec, eq_ratCast, w370229, mulVec_zero] at this
    exact sub_eq_zero.1 this
  obtain ⟨m, m0, hm⟩ := w032868 M0 c w136914 w617143 w020316
  have im := pow_mul_pow_eq_one m w136914
  have fx : v083616 ℝ (τ ^ m) *ᵥ x = x := by rw [map_pow]; exact w786718 w796490 m
  refine ⟨τ ^ m, ⟨⟨w011938 w698502 m, fun z hz => ?_⟩, w894199 (Fact.out : l.Prime).pos im (w494090 w617143 m) (w494090 w020316 m), hm⟩, j * m, w ^ m,
    mul_pos w271445 m0, fx, w011938 w661122 m, (w953290 ((w080424.trans_le (min_le_right _ _)).le.trans (pow_le_one₀ w575353.le v385814.le)) m).trans_lt
      (w080424.trans_le (min_le_left _ _)), ?_, (cm.pow_right m).eq⟩
  · exact R.w407083 (w473014 (Rat.castHom ℝ) (w011938 w698502 m)) (g' := v083616 ℝ (τ' ^ m)) (by rw [← map_mul, im, map_one])
      (connectedComponentIn_subset _ _ hx) (fx.symm ▸ hx) (show z ∈ connectedComponentIn _ x from connectedComponentIn_eq hx ▸ hz)
  · show v083616 ℚ_[l] (τ ^ m) = _
    rw [map_pow, w353366, (cm.pow_left j).mul_pow, ← pow_mul]

def w646979 : Prop := ∀ (D : w063846) (l : ℕ) [Fact l.Prime] (M : ℕ) (s : w427199 D.n ℚ_[l]) (a : w295602 D.n ℚ_[l]), 0 < M → M.Coprime l →
  Lie.v298013 D.L s → (∀ x, ad D.L ℚ_[l] a *ᵥ ad D.L ℚ_[l] a *ᵥ x = 0 → ad D.L ℚ_[l] a *ᵥ x = 0) →
  (∀ b, ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧
    ∀ b', ad D.L ℚ_[l] a *ᵥ b' = 0 → ad D.L ℚ_[l] b *ᵥ b' = 0) → ∀ ε > 0, ∃ τ ∈ w265173 D l M, ∃ (j : ℕ) (v v' : w427199 D.n ℚ_[l]),
      0 < j ∧ (∃ x ∈ D.X, W.w039537 τ x = x) ∧ Lie.v298013 D.L v ∧ Lie.v298013 D.L v' ∧ w625294 ε v 1 ∧ w625294 ε v' 1 ∧ v734540 τ * v = v * s ^ j * v' ∧
        s * v' = v' * s

omit [Fact l.Prime] in
theorem w232697 (w293067 : w810138.w883958) (w079641 : w810138.v972529) : w646979 := by
  intro D l _ M s a M0 c as sp h ε e
  have e1 : 0 < min ε 1 := lt_min e one_pos
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have w450000 : Continuous fun t : w295602 D.n ℝ => (⟨t, trivial⟩ : (⊤ : Submodule ℝ (w295602 D.n ℝ))) := continuous_id.subtype_mk _
  obtain ⟨t, ⟨⟨x, -, hx, -, w370229⟩, pd⟩, v, a', w691979, w269440, ta, w595371⟩ := w788783
    (((w450000.tendsto D.y₀).eventually (w623611 (V := ⊤) w253539 (fun _ _ _ _ => trivial) trivial univ_mem)).and (w864904 D.mem))
    (w358394 sp (fun b b' m m' => (h b m).2 b' m') e1)
  obtain ⟨v', w136914, w733006, w158687⟩ := w244725 (w269440.trans_le (min_le_right _ _))
  obtain ⟨s', is⟩ := as.1.exists_right_inv
  have w037855 := mul_eq_one_comm.1 w136914
  have w321856 : ∀ X : w427199 D.n ℚ_[l], v' * (v * X) = X := fun X => by rw [← mul_assoc, w037855, one_mul]
  have w605449 : ∀ X : w427199 D.n ℚ_[l], v * (v' * X) = X := fun X => by rw [← mul_assoc, w136914, one_mul]
  have w776711 : ∀ z, (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → ad D.L ℚ_[l] a *ᵥ v' *ᵥ z = 0 := fun z hz => w595371 _ (by
    have := (w691979.v308409 w136914).w059037 (v *ᵥ a') z
    rwa [mulVec_mulVec a', w037855, one_mulVec, ← ta, hz, mulVec_zero, eq_comm] at this)
  obtain ⟨τ, w966285, j, w, w271445, fx, w661122, w080424, w353366, cm⟩ := w099884 D (R.w410811 w293067 w079641 _) M0 c hx w370229 pd (s := v * s * v') (s' := v * s' * v')
    (by rw [mul_assoc, mul_assoc v s', w321856, mul_assoc, ← mul_assoc s, is, one_mul, w136914]) ((w691979.mul as.2).mul (w691979.v308409 w136914))
    (fun z hz => ⟨by rw [← mulVec_mulVec, ← mulVec_mulVec, (h _ (w776711 z hz)).1, mulVec_mulVec, w136914, one_mulVec], fun z' hz' => by
      have := w691979.w059037 (v' *ᵥ z) (v' *ᵥ z')
      rwa [(h _ (w776711 z hz)).2 _ (w776711 z' hz'), mulVec_zero, mulVec_mulVec z, mulVec_mulVec z', w136914, one_mulVec, one_mulVec,
        eq_comm] at this⟩) e1
  have d' : ‖v' * w * v - 1‖ < min ε 1 := by
    rw [show v' * w * v - 1 = v' * (w - 1) * v by rw [mul_sub, sub_mul, mul_one, w037855]]
    exact ((w962180 w733006 _).trans (w110838 w158687 _)).trans_lt w080424
  obtain ⟨u, w542239, -⟩ := w244725 (d'.trans_le (min_le_right _ _))
  have pj : ∀ j : ℕ, (v * s * v') ^ j = v * s ^ j * v' := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, mul_one, w136914]
    | succ j ih => rw [pow_succ, pow_succ, ih]; simp only [mul_assoc, w321856]
  refine ⟨τ, w966285, j, v, v' * w * v, w271445, ⟨x, hx, fx⟩, ⟨IsUnit.of_mul_eq_one _ w136914, w691979⟩,
    ⟨IsUnit.of_mul_eq_one _ w542239, ((w691979.v308409 w136914).mul w661122).mul w691979⟩, (w015743 e).1 (w269440.trans_le (min_le_left _ _)),
    (w015743 e).1 (d'.trans_le (min_le_left _ _)), ?_, ?_⟩
  · rw [w353366, pj]; simp only [mul_assoc]
  · have := congrArg (fun X => v' * (X * v)) cm
    simpa only [mul_assoc, w321856, w037855, mul_one] using this

omit [Fact l.Prime] in
theorem v918804 (w293067 : w810138.w883958) (w079641 : w810138.v972529) : w589770 := fun D l _ M s a M0 c as sp =>
  w232697 w293067 w079641 D l M s a M0 c as fun _ => w145443 sp

end w581521.E.w590302
