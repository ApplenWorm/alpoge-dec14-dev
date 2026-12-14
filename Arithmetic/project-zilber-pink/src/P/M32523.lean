import P.M96277

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem w143928.v873474 {P Q : ℕ → Prop} (h : w143928 P) (h' : w143928 Q) : w143928 fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M h0 hd => ⟨h₁ M h0 ((dvd_mul_right a b).trans hd), h₂ M h0 ((dvd_mul_left b a).trans hd)⟩⟩
theorem w143928.mono {P Q : ℕ → Prop} (h : w143928 P) (h' : ∀ M, 0 < M → P M → Q M) : w143928 Q :=
  let ⟨a, ha, h₁⟩ := h
  ⟨a, ha, fun M h0 hd => h' M h0 (h₁ M h0 hd)⟩
theorem w661483 {α : Type} {𝒰 : Ultrafilter ℕ} {P : α → Prop} {Q : ℕ → α → Prop}
    (h : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x, P x ∧ Q m x) : ∃ a : ℕ → α, (∀ m, P (a m)) ∧ ∀ᶠ m in (𝒰 : Filter ℕ), Q m (a m) := by
  classical
  obtain ⟨m₀, x₀, h₀, -⟩ := h.exists
  refine ⟨fun m => if h : ∃ x, P x ∧ Q m x then h.choose else x₀, fun m => ?_, h.mono fun m hm => ?_⟩
  · by_cases hm : ∃ x, P x ∧ Q m x
    · simp only [dif_pos hm]; exact hm.choose_spec.1
    · simp only [dif_neg hm]; exact h₀
  · simp only [dif_pos hm]; exact hm.choose_spec.2

theorem w145791 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : m.degree = k := by
    by_contra hn
    exact (mem_support_iff.1 hm) (h.coeff_eq_zero hn)
  have e : ∑ i ∈ m.support, m i = k := this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring
theorem w858241 {A κ : Type} {θ : A → κ → ℂ} {K : Set ℂ} {f : A → ℂ} (hf : f ∈ F.w704162 θ K) {a b : A}
    (h : w478944 (θ a) (θ b)) : f b = 0 ↔ f a = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, e⟩ := h
  simp only [e, w145791 hP, mul_eq_zero, pow_eq_zero_iff', hs, false_and, false_or]
theorem w706215 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (K : Set ℂ) {a b : A} (h : w478944 (θ a) (θ b)) :
    F.v807956 X θ K b = F.v807956 X θ K a := by
  ext t
  exact and_congr_right fun _ => forall₂_congr fun f hf => by rw [w858241 hf h]
theorem w930791 {A κ : Type} {X : Set A} (θ : A → κ → ℂ) (K : Set ℂ) {a : A} (h : a ∈ X) : a ∈ F.v807956 X θ K a :=
  ⟨h, fun _ _ h => h⟩
theorem w434812 {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (K : Set ℂ) (a : A) :
    F.v556251 X (F.w704162 θ K) (F.v807956 X θ K a) :=
  ⟨{f ∈ F.w704162 θ K | f a = 0}, fun _ h => h.1, by
    ext t; exact and_congr_right fun _ => ⟨fun h f hf => h f hf.1 hf.2, fun h f hf h0 => h f ⟨hf, h0⟩⟩⟩
theorem w540491 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Set ℂ} {a : A} {V : Set A}
    (hV : F.v556251 X (F.w704162 θ K) V) (h : a ∈ V) : F.v807956 X θ K a ⊆ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact fun t ht => ⟨ht.1, fun f hf => ht.2 f (hT hf) (h.2 f hf)⟩
theorem w951817 {A κ : Type} (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') : F.w704162 θ K ⊆ F.w704162 θ K' :=
  fun _ ⟨k, P, a, b, c⟩ => ⟨k, P, a, fun m => h (b m), c⟩
theorem w467120 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K K' : Set ℂ} (h : K ⊆ K') {V : Set A}
    (hV : F.v556251 X (F.w704162 θ K) V) : F.v556251 X (F.w704162 θ K') V :=
  let ⟨T, a, b⟩ := hV
  ⟨T, a.trans (w951817 θ h), b⟩

theorem w556295 {x : ℂ} : x ∈ F.w340002 ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
instance : IsAlgClosed F.w340002 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem w178316 : (F.w340002 : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ h => w556295.1 h
instance : Countable F.w340002 := w178316.to_subtype
theorem w996827 {K : Subfield ℂ} [IsAlgClosed K] {x : ℂ} (h : IsAlgebraic K x) : x ∈ K := by
  have := minpoly.mem_range_of_degree_eq_one K x (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h.isIntegral))
  obtain ⟨y, rfl⟩ := this
  exact y.2
theorem w318787 (E : Subfield ℂ) {x : ℂ} (h : x ∈ F.w340002) : IsAlgebraic E x := (w556295.1 h).tower_top E
theorem w374978 (K : Subfield ℂ) [IsAlgClosed K] : F.w340002 ≤ K := fun _ h => w996827 (w318787 K h)
theorem w105842 (σ : ℂ ≃+* ℂ) {x : ℂ} (h : x ∈ F.w340002) : σ x ∈ F.w340002 :=
  w556295.2 ((w556295.1 h).algHom σ.toRingHom.toRatAlgHom)
theorem w279180 {t : Set ℂ} (ht : t.Finite) (h : t ⊆ F.w340002) :
    ∃ E : Subfield ℂ, FiniteDimensional ℚ E ∧ t ⊆ E ∧ E ≤ F.w340002 := by
  have := ht.to_subtype
  have hf : FiniteDimensional ℚ (IntermediateField.adjoin ℚ t) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (w556295.1 (h hx)).isIntegral
  refine ⟨(IntermediateField.adjoin ℚ t).toSubfield, hf, IntermediateField.subset_adjoin ℚ t, ?_⟩
  exact (IntermediateField.adjoin_le_iff (T := algebraicClosure ℚ ℂ)).2 h
theorem w005768 {M : ℕ} (hM : 0 < M) : ex (1 / (2 * M ^ 2)) ∈ F.w340002 := by
  refine w556295.2 (IsAlgebraic.of_pow (n := 2 * M ^ 2) (by positivity) ?_)
  have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have : ex (1 / (2 * M ^ 2)) ^ (2 * M ^ 2) = 1 := by
    rw [ex, ← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast; field_simp
  rw [this]; exact isAlgebraic_one

theorem v109832 {σ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} :
    Over K P ↔ ∃ Q : MvPolynomial σ K, map K.subtype Q = P := by
  constructor
  · intro h
    refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, h m⟩, ?_⟩
    rw [map_sum]; simp only [map_monomial]; exact P.as_sum.symm
  · rintro ⟨Q, rfl⟩ m
    rw [coeff_map]; exact (Q.coeff m).2
theorem w890535 {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (f : σ → MvPolynomial τ ℂ)
    (hf : ∀ i, Over K (f i)) : Over K (bind₁ f P) := by
  obtain ⟨Q, rfl⟩ := v109832.1 h
  choose f' hf' using fun i => v109832.1 (hf i)
  exact v109832.2 ⟨bind₁ f' Q, by rw [map_bind₁]; simp only [hf']⟩
theorem w701656 {σ : Type} (K : Subfield ℂ) (i : σ) : Over K (X i : MvPolynomial σ ℂ) := v109832.2 ⟨X i, map_X _ _⟩
theorem w172925 {σ : Type} {K : Subfield ℂ} {c : ℂ} (h : c ∈ K) : Over K (C c : MvPolynomial σ ℂ) :=
  v109832.2 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem Over.mul {σ : Type} {K : Subfield ℂ} {P Q : MvPolynomial σ ℂ} (h : Over K P) (h' : Over K Q) : Over K (P * Q) := by
  obtain ⟨P, rfl⟩ := v109832.1 h
  obtain ⟨Q, rfl⟩ := v109832.1 h'
  exact v109832.2 ⟨P * Q, map_mul _ _ _⟩
theorem w979088 {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    eval x (bind₁ f P) = eval (fun i => eval x (f i)) P := eval₂Hom_bind₁ _ _ _ _
theorem w978083.v011456 {σ τ : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → τ → ℂ} {ξ : τ → ℂ} (h : w978083 K 𝒰 x ξ)
    (f : σ → MvPolynomial τ ℂ) (hf : ∀ i, Over K (f i)) :
    w978083 K 𝒰 (fun m i => eval (x m) (f i)) (fun i => eval ξ (f i)) := fun P hP => by
  simpa only [w979088] using h _ (w890535 hP f hf)
theorem w978083.comp {σ τ : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → τ → ℂ} {ξ : τ → ℂ} (h : w978083 K 𝒰 x ξ)
    (e : σ → τ) : w978083 K 𝒰 (fun m i => x m (e i)) (fun i => ξ (e i)) := by
  simpa only [eval_X] using h.v011456 (fun i => X (e i)) fun i => w701656 K _
theorem w475112 {κ : Type} {K : Subfield ℂ} {P : MvPolynomial κ ℂ} (h : Over K P) (c₀ : κ) : ∃ (n : ℕ) (Q : MvPolynomial κ ℂ),
    Q.IsHomogeneous n ∧ Over K Q ∧ ∀ x : κ → ℂ, x c₀ ≠ 0 → eval x Q = x c₀ ^ n * eval (fun c => x c / x c₀) P := by
  refine ⟨P.totalDegree, ∑ k ∈ Finset.range (P.totalDegree + 1), X c₀ ^ (P.totalDegree - k) * homogeneousComponent k P,
    IsHomogeneous.sum _ _ _ fun k hk => ?_, fun m => ?_, fun x hx => ?_⟩
  · have := (isHomogeneous_X_pow (R := ℂ) c₀ (P.totalDegree - k)).mul (homogeneousComponent_isHomogeneous k P)
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))] at this
  · rw [coeff_sum]
    refine K.sum_mem fun k _ => Over.mul (v109832.2 ⟨X c₀ ^ (P.totalDegree - k), by simp⟩) (fun m' => ?_) m
    rw [coeff_homogeneousComponent]; split_ifs
    exacts [h m', K.zero_mem]
  · conv_rhs => rw [← sum_homogeneousComponent P]
    rw [sum_homogeneousComponent P, map_sum]
    conv_rhs => rw [show eval (fun c => x c / x c₀) P = ∑ k ∈ Finset.range (P.totalDegree + 1),
      eval (fun c => x c / x c₀) (homogeneousComponent k P) by rw [← map_sum, sum_homogeneousComponent]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have e : x = x c₀ • fun c => x c / x c₀ := by ext c; simp [mul_div_cancel₀, hx]
    have e2 := w145791 (homogeneousComponent_isHomogeneous k P) (x c₀) fun c => x c / x c₀
    rw [← e] at e2
    rw [map_mul, map_pow, eval_X, e2, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
theorem w492480 (hR : w771037) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A}
    (ha : θ a ≠ 0) (h : a ∈ F.v807956 X θ K b) : v857391 K (θ a) ≤ v857391 K (θ b) := by
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 ha
  have hb : θ b c₀ ≠ 0 := fun h0 => hc (by
    simpa using h.2 _ ⟨1, MvPolynomial.X c₀, isHomogeneous_X _ _, w701656 K c₀, rfl⟩ (by simpa using h0))
  have hb' : θ b ≠ 0 := fun h0 => hb (by rw [h0]; rfl)
  obtain ⟨j, hj⟩ := ((hR κ κ K _ _ ha ha).1 c₀ hc _).1 le_rfl
  refine ((hR κ κ K _ _ hb' hb').1 c₀ hb _).2 ⟨j, algebraicIndependent_iff.2 fun P hP => algebraicIndependent_iff.1 hj P ?_⟩
  obtain ⟨n, Q, h1, h2, h3⟩ := w475112 (v109832.2 ⟨rename j P, rfl⟩) c₀
  have key : ∀ x : κ → ℂ, eval x (map K.subtype (rename j P)) = aeval (fun i => x (j i)) P := fun x => by
    rw [eval_map, eval₂_rename]; rfl
  have := h.2 _ ⟨n, Q, h1, h2, rfl⟩ (by simp only [h3 _ hb, key, hP, mul_zero])
  simp only [h3 _ hc, key] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hc)
theorem w918285 (hR : w771037) {κ : Type} [Fintype κ] {K : Subfield ℂ} [IsAlgClosed K] {x : κ → ℂ} (hx : x ≠ 0) :
    v857391 K x = 0 ↔ ∀ c₀ i, x i / x c₀ ∈ K := by
  constructor
  · intro h c₀ i
    by_cases hc : x c₀ = 0
    · rw [hc, div_zero]; exact K.zero_mem
    by_contra hn
    have : 1 ≤ v857391 K x := ((hR κ κ K _ _ hx hx).1 c₀ hc 1).2
      ⟨fun _ => i, algebraicIndependent_unique_type_iff.2 fun ha => hn (w996827 ha)⟩
    omega
  · intro h
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 hx
    by_contra hn
    obtain ⟨j, hj⟩ := ((hR κ κ K _ _ hx hx).1 c₀ hc 1).1 (by omega)
    exact hj.transcendental 0 (isAlgebraic_algebraMap (⟨_, h c₀ (j 0)⟩ : K))
theorem w604793 (hR : w771037) {κ κ' : Type} [Fintype κ] [Fintype κ'] {K : Subfield ℂ} {x : κ → ℂ} {y : κ' → ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : w854883 K x y) : v857391 K y ≤ v857391 K x := by
  obtain ⟨-, a, b, -⟩ := hR κ κ' K x y hx hy
  have := b.1 h
  omega

theorem w819045 {G : ℕ} {𝔩 w431854 : Lie G} (h : 𝔩 ≤ w431854) : v015092 𝔩 ≤ v015092 w431854 := Submodule.span_mono (Set.image_mono h)
theorem w177861 {G : ℕ} {𝔩 w431854 : Lie G} (h : 𝔩 ≤ w431854) (T : w300491 G) : w457948 𝔩 T ≤ w457948 w431854 T :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))
theorem w208748 {𝔩 w431854 : Lie (g + r)} (h : 𝔩 ≤ w431854) (T : w300491 (g + r)) : v460018 𝔩 T ⊆ v460018 w431854 T := fun _ a => ⟨a.1, w819045 h a.2⟩
theorem w529582 (𝔩 : Lie (g + r)) {T : w300491 (g + r)} (h : T ∈ w982834 g r) : T ∈ v460018 𝔩 T := ⟨h, by simp⟩
theorem w668408.w784722 {𝔥 : Lie (g + r)} {T₀ T : w300491 (g + r)} (h : w668408 𝔥 T₀) : T ∈ v460018 𝔥 T₀ ↔ w668408 𝔥 T :=
  ⟨fun a => ⟨a.1, h.2.1, by simpa using (v015092 𝔥).add_mem a.2 h.2.2⟩, fun a => ⟨a.1, (v015092 𝔥).sub_mem a.2.2 h.2.2⟩⟩
theorem w668408.w898133 {𝔥 : Lie (g + r)} {T₀ T : w300491 (g + r)} (h : w668408 𝔥 T₀) (h' : w668408 𝔥 T) : v460018 𝔥 T = v460018 𝔥 T₀ := by
  ext x; rw [h.w784722, h'.w784722]
theorem w668408.up {𝔥 w643958 : Lie (g + r)} {T : w300491 (g + r)} (h : w668408 𝔥 T) (hl : 𝔥 ≤ w643958) (hp : ∀ A ∈ w643958, w155687 A) : w668408 w643958 T :=
  ⟨h.1, hp, w819045 hl h.2.2⟩
theorem v834731 {G : ℕ} (T : w300491 G) : v089970 (1 : w467740 G).1 T = T := by
  have : ((1 : w467740 G).1.map (Int.cast : ℤ → ℂ)) = fromBlocks 1 0 0 1 := by
    rw [fromBlocks_one]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [v089970, den, this, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp
theorem w884074 {G : ℕ} (Γ : Subgroup (w467740 G)) {X : Set (w300491 G)} {T : w300491 G} (h : T ∈ X) : T ∈ w059429 Γ X :=
  ⟨1, Γ.one_mem, T, h, (v834731 T).symm⟩
theorem w253176 {G : ℕ} (Γ : Subgroup (w467740 G)) {X Y : Set (w300491 G)} (h : X ⊆ Y) : w059429 Γ X ⊆ w059429 Γ Y :=
  fun _ ⟨γ, a, T, b, c⟩ => ⟨γ, a, T, h b, c⟩
theorem w622667 {𝔩 : Lie (g + r)} {N N' : ℕ} (h : w117227 𝔩 N) (hN : N ≤ N') : w117227 𝔩 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨c, B, d, e⟩ => ⟨c, B, fun i j => (d i j).trans (by exact_mod_cast hN), e⟩)⟩
theorem w231131 {G : ℕ} (γ δ : w467740 G) : v886128 (γ * δ).1 = v886128 γ.1 * v886128 δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem w973586 {G : ℕ} (γ : w467740 G) : v886128 γ⁻¹.1 = (v886128 γ.1)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← w231131, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
theorem w066414 {G : ℕ} (γ : w467740 G) {𝔩 w431854 : Lie G} (h : w773707 (v886128 γ.1) 𝔩 w431854) : w773707 (v886128 γ⁻¹.1) w431854 𝔩 := fun A => by
  have e : v886128 γ.1 * v886128 γ⁻¹.1 = 1 := by
    rw [← w231131, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [h, ← w973586, ← w973586, inv_inv]
  simp only [← Matrix.mul_assoc, e, Matrix.one_mul]
  rw [Matrix.mul_assoc, e, Matrix.mul_one]

theorem w875297 (h5 : w008834) (w004267 : w149117) : w883798 := by
  intro g r 𝔮 𝔟 w271382 𝔲 w200115 a a' s hu ha hw ha'
  obtain ⟨⟨l1, w079641, w166225, w285968⟩, ex⟩ := s
  have pb : ∀ A ∈ 𝔟, w155687 A := fun A h => ha.2.1 A (l1 h)
  have f := (h5 g r).2.2
  have nb : ∀ T, w668408 𝔮 T → w496948 𝔟 T := fun T h => ((f T h.1).2.2.2.1 𝔟 pb).2 (((f T h.1).2.1 𝔮 h.2.2).trans w079641)
  have w831843 : ∀ 𝔥 T, w668408 𝔥 T → w496948 𝔥 T := fun 𝔥 T h => ((f T h.1).2.2.1 𝔥 h).1
  have w564880 : w668408 𝔮 a' := ha'.up w166225 ha.2.1
  obtain ⟨w011662, w821038, w841755⟩ := (w004267 g r 𝔟 a (nb a ha)).2.1 a' hw
  obtain ⟨a'', w'', h'', m''⟩ := ex a ha
  have n'' := (w004267 g r w271382 a'' (w831843 _ _ h'')).2.2.2.1 𝔟 (nb _ (h''.up w166225 ha.2.1))
  have m' : w457948 (w271382 ⊓ 𝔟) a' = Module.finrank ℚ w200115 := by
    rw [← m'']
    refine ((w004267 g r _ a'' n''.1).2.1 a' ?_).2.2
    rw [n''.2.1, ((w004267 g r 𝔟 a (nb a ha)).2.1 a'' w'').2.1]
    exact ⟨h''.w784722.2 ha', hw⟩
  have w419095 : ∀ S ∈ w200115, S.IsSymm := fun S hS => by
    have := (pb _ ((w285968.trans inf_le_right) (LieSubalgebra.subset_lieSpan ⟨S, hS, rfl⟩))).1
    simp only [w238469, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add] at this
    ext i j
    have e := congrFun (congrFun this (.inr (finSumFinEquiv (.inr i)))) (.inr (finSumFinEquiv (.inr j)))
    simp at e
    simp only [transpose_apply]
    linarith
  obtain ⟨-, nu, mu, -⟩ := (f a' w564880.1).2.2.2.2.2 w200115 w419095
  have w222759 : ∀ T 𝔥, w668408 𝔥 T → v804134 T ≤ 𝔥 := fun T 𝔥 h => (f T h.1).2.1 𝔥 h.2.2
  have u1 : w240665 𝔲 a ≤ 𝔮 := sup_le (w222759 _ _ ha) (hu.trans l1)
  have w780697 : w240665 w200115 a' ≤ w271382 := sup_le (w222759 _ _ ha') (w285968.trans inf_le_left)
  have A1 : w668408 (w240665 𝔲 a) a := (f a ha.1).1.up le_sup_left fun A h => ha.2.1 A (u1 h)
  have A2 : w668408 (w240665 w200115 a') a' := (f a' w564880.1).1.up le_sup_left fun A h => ha'.2.1 A (w780697 h)
  have s1 := ((w004267 g r 𝔟 a (nb a ha)).2.2.2.1 _ (w831843 _ _ A1)).2.2.2.2 (u1.trans w079641)
  have s2 := ((w004267 g r 𝔟 a' w011662).2.2.2.1 _ (w831843 _ _ A2)).2.2.2.2 (w780697.trans (w166225.trans w079641))
  have w971503 : w668408 (𝔟 ⊔ w240665 𝔲 a) a := A1.up le_sup_right s1.1.2.1
  have w643057 : w668408 (𝔟 ⊔ w240665 w200115 a') a' := A2.up le_sup_right s2.1.2.1
  have w564293 : w668408 (𝔟 ⊔ w240665 𝔲 a) a' := w971503.w784722.1 (w208748 le_sup_left _ hw)
  have w078233 : w668408 (𝔟 ⊔ w240665 w200115 a') a := w643057.w784722.1 (w208748 le_sup_left _ (w821038 ▸ w529582 𝔟 ha.1))
  have e : 𝔟 ⊔ w240665 w200115 a' = 𝔟 ⊔ w240665 𝔲 a :=
    le_antisymm (sup_le le_sup_left (sup_le (w222759 _ _ w564293) ((w285968.trans inf_le_right).trans le_sup_left)))
      (sup_le le_sup_left (sup_le (w222759 _ _ w078233) (hu.trans le_sup_left)))
  have e1 := ((w004267 g r _ a s1.1).2.1 a' (w971503.w784722.2 w564293)).2.2
  have e2 : w457948 (𝔟 ⊓ w240665 w200115 a') a' = Module.finrank ℚ w200115 :=
    le_antisymm (m' ▸ w177861 (le_inf (inf_le_right.trans w780697) inf_le_left) _)
      (mu ▸ w177861 (le_inf (w285968.trans inf_le_right) le_sup_right) _)
  have t := (w004267 g r 𝔟 a' w011662).2.2.2.1 _ (w831843 _ _ ha')
  have w624511 := t.2.2.2.2 (w166225.trans w079641)
  have w694113 : w457948 𝔮 a' ≤ w457948 (𝔟 ⊔ w271382) a' := by
    refine le_trans (((w004267 g r 𝔮 a' (w831843 _ _ w564880)).2.2.2.1 _ w624511.1).2.2.2.1.1 fun T hT => ?_) (w177861 inf_le_right _)
    have hT' := w564880.w784722.1 hT
    obtain ⟨T', w247127, w187560, -⟩ := ex T hT'
    refine (ha'.up le_sup_right w624511.1.2.1).w784722.2 ⟨hT.1, w624511.1.2.1, ?_⟩
    simpa using (v015092 (𝔟 ⊔ w271382)).sub_mem (w819045 le_sup_right w187560.2.2) (w819045 le_sup_left w247127.2)
  have w033666 := w177861 (sup_le l1 w166225) a'
  have w574061 := ((w004267 g r 𝔮 a (w831843 _ _ ha)).2.1 a' (ha.w784722.2 w564880)).2.2
  have s1' := s1.2
  have s2' := s2.2
  have w410485 := w624511.2
  rw [e] at s2'
  rw [inf_comm] at m' w285968
  refine ⟨by omega, by omega, ?_⟩
  rw [← w821038, ← t.2.1]
  refine Set.Subset.antisymm (((w004267 g r _ a' t.1).2.2.2.1 _ nu).2.2.2.1.2 ?_) (w208748 w285968 _)
  rw [m', ← mu]; exact w177861 (le_inf w285968 le_rfl) _
end w228282
