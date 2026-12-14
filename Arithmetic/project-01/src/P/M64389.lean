import P.M25093
import P.M18963
import P.M88099
import P.M73863
set_option autoImplicit false

noncomputable section
namespace w810138.w527224.R
open Matrix Complex Filter Topology
open w810138.w468798 (w541248 sym w074208 w624951 w052118 v996760 w925139 v017302 w468274 w177209 w990159)
open w810138.w250134 (IC w455416 w377109 v436134 val w059768 v827334 w357067 w418758)
variable {g M m n : ℕ}

theorem w283452 (hM : 0 < M) (h4 : 4 ∣ M) (b : v574918 g) : ∃ (c : w529675 g M) (b₀ k : v574918 g), b = b₀ + (4 : ℤ) • k ∧
    ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b₀ i := by
  obtain ⟨e, rfl⟩ := h4
  have h : ∀ i, ∃ a : ℕ, a < 4 ∧ (a : ℤ) = b i % 4 := fun i => ⟨(b i % 4).toNat, by omega, by omega⟩
  choose a h1 h2 using h
  refine ⟨fun i => ⟨a i * e, Nat.mul_lt_mul_of_pos_right (h1 i) (by omega)⟩, fun i => a i, fun i => b i / 4,
    funext fun i => ?_, fun i => by push_cast; ring⟩
  have := h2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; omega
theorem w922529 {F : Type} [CommRing F] {l : ℤ} {ζ : ℤ → F} {u : v574918 g → F} (S : w911996 (2 * l) ζ u) (b k : v574918 g) :
    ∃ j, u (l • (b + (4 : ℤ) • k)) = ζ j * u (l • b) :=
  ⟨_, by rw [← S.w443008 (l • b) k]; congr 1; module⟩
theorem w950696 (hM : 0 < M) {l : ℕ} (hl : 0 < l) {c : w529675 g M} {b : v574918 g} (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i)
    (τ : w300491 g) : w259060 (2 * l) τ ((l : ℤ) • b) = w814753 M τ c := by
  rw [w259060, w814753]; congr 1; ext i
  have : (4 : ℚ) * (c i : ℕ) = M * b i := by exact_mod_cast h i
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast; field_simp; linear_combination -this
theorem w535501 (hM : 0 < M) {l : ℕ} (hl : 0 < l) {c : w529675 g M} {b : v574918 g} (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i)
    (c₀ : w529675 g M) (τ : w300491 g) : v482476 l c₀ τ ((l : ℤ) • b) = v455516 M c₀ τ c := by rw [v482476, w950696 hM hl h, v455516]
theorem w808102 (H : w777587) {l : ℕ} (hl : 0 < l) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    w911996 (2 * (l : ℤ)) (w977481 (2 * l)) (w259060 (2 * l) τ) ∧ w070671 (2 * (l : ℤ)) (w259060 (2 * l) τ) := H g (2 * l) (by omega) τ hτ
theorem w113747 (H : w777587) {l : ℕ} (hl : 0 < l) (c₀ : w529675 g M) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    w911996 (2 * (l : ℤ)) (w977481 (2 * l)) (v482476 l c₀ τ) := by
  have : v482476 l c₀ τ = fun a => (w814753 M τ c₀)⁻¹ * w259060 (2 * l) τ a := by ext a; rw [v482476, div_eq_inv_mul]
  rw [this]; exact w557246.w457717 (w808102 H hl hτ).1 _
theorem w525053 {F : Type} [Field F] (hM : 0 < M) (h4 : 4 ∣ M) {l : ℤ} (hl : l ≠ 0) {ζ : ℤ → F} {u : v574918 g → F}
    (S : w911996 (2 * l) ζ u) (s : Set F)
    (h : ∀ (b : v574918 g) (c : w529675 g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → u (l • b) ∈ IC s) :
    (∀ k, ζ k ∈ IC s) ∧ ∀ a, 2 ^ g * u a ∈ IC s := by
  have h0 : 2 * l ≠ 0 := by omega
  refine ⟨fun k => w250134.w521119.2 fun O _ => (O.valuation_le_one_iff _).1 (w557246.w522322 _ S h0 k).le,
    fun a => w250134.w521119.2 fun O hO => (O.valuation_le_one_iff _).1 (w557246.w176284 _ S h0 (fun x => ?_) a)⟩
  obtain ⟨c, b, k, e, hc⟩ := w283452 hM h4 ((2 : ℤ) • x)
  obtain ⟨j, hj⟩ := w922529 S b k
  rw [mul_comm, mul_smul, e, hj, map_mul, w557246.w522322 _ S h0, one_mul]
  exact (O.valuation_le_one_iff _).2 (w250134.w521119.1 (h b c hc) O hO)

theorem w691945 {σ L : Type} [Field L] [CharZero L] {T : σ → L} {a : L} :
    (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom.IsIntegralElem a ↔ a ∈ w377109 T := by
  rw [w250134.w912447, w250134.w160371]
  refine ⟨fun h O h1 h2 => h O fun x => ?_, fun h O h1 => h O (fun i => by simpa using h1 (MvPolynomial.X i))
    fun q => by simpa using h1 (MvPolynomial.C q)⟩
  induction x using MvPolynomial.induction_on with
  | C q => simpa using h2 q
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using h1 i)
theorem w532761 {σ L : Type} [Field L] [CharZero L] {T : σ → L} (φ : w377109 T →+* ℂ) {a : L} (h : a ∈ w377109 T) :
    val φ a ∈ w377109 fun i => val φ (T i) := by
  obtain ⟨P, hP, e⟩ := w691945.2 h
  let j := (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom.codRestrict (w377109 T) fun x =>
    w691945.1 (RingHom.isIntegralElem_map _)
  have h1 : P.eval₂ j ⟨a, h⟩ = 0 := Subtype.ext ((Polynomial.hom_eval₂ P j (w377109 T).subtype _).trans e)
  have h2 : (MvPolynomial.aeval fun i => val φ (T i) : MvPolynomial σ ℚ →ₐ[ℚ] ℂ).toRingHom = φ.comp j :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by
      refine (MvPolynomial.aeval_X _ i).trans ((w250134.w273828 φ (w250134.w113124 T i)).trans (congrArg φ (Subtype.ext ?_)))
      exact (MvPolynomial.aeval_X T i).symm
  refine w691945.1 ⟨P, hP, ?_⟩
  rw [h2, w250134.w273828 φ h, ← Polynomial.hom_eval₂, h1, map_zero]
theorem w819266 {L : Type} [Field L] {A : Subring L} (φ : A →+* ℂ) {I : v167553 g M m} {X : ℕ} {ξ : Fin m → L}
    (hξ : ∀ i, ξ i ∈ A) {t : w568236 g M} (h : Is I X ξ t) : Is I X (fun i => val φ (ξ i)) t := by
  rcases t with ⟨T, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, ?_, ?_, ?_, fun c => ?_⟩
    · rw [← w250134.w427006 φ T fun c _ => hξ _, ← w250134.v939105 φ (hξ _) (prod_mem fun c _ => hξ _), h2, w250134.v511997]
    · rw [← w250134.w427006 φ T fun c _ => hξ _, ← w250134.v939105 φ (hξ _) (prod_mem fun c _ => hξ _), h3, w250134.v511997]
    · exact (congrArg (val φ) h4).trans (w250134.v701206 φ (hξ _) (hξ _))
    · exact (w250134.v701206 φ (hξ _) (hξ _)).symm.trans ((congrArg (val φ) (h5 c)).trans (w250134.v939105 φ (hξ _) (hξ _)))
  · obtain ⟨h1, h2, h3, h4, h5, w911673, h7, w376869⟩ := h
    refine ⟨h1, h2, h3, congrArg (val φ) h4, fun c => congrArg (val φ) (h5 c),
      fun c hc => (congrArg (val φ) (w911673 c hc)).trans (w250134.v767216 φ), fun c hc => ⟨?_, ?_⟩, w376869⟩
    · rw [← w250134.v855644 φ (hξ _), ← w250134.v855644 φ (hξ _), ← w250134.v939105 φ (pow_mem (hξ _) _) (hξ _), (h7 c hc).1]
    · rw [← w250134.v939105 φ (hξ _) (hξ _), (h7 c hc).2, w250134.v511997]

section
variable {d : Type} [Fintype d] {r : ℝ} {y : d → ℂ} {f f' : ℂ → ℂ}
theorem w671177 : w849500 r y f ↔ AnalyticOnNhd ℂ f v017302 ∧ ∀ u ∈ v017302, f u ∈ w377109 (w617739 r y u) := by
  refine ⟨fun ⟨a, P, b, c⟩ => ⟨a, fun u hu => w691945.1 ⟨P, b, c u hu⟩⟩, fun ⟨a, b⟩ => ⟨a, w994896.w057004
    (isOpen_lt continuous_const continuous_im) ((convex_halfSpace_im_gt 0).isConnected ⟨I, by simp⟩) ?_ a
    fun u hu => w691945.2 (b u hu)⟩⟩
  rintro (_ | i)
  · exact fun u _ => (w994896.w270026.const_mul (r : ℂ)).analyticAt u
  · exact analyticOnNhd_const
theorem w643466 (h : w849500 r y f) (h' : w849500 r y f') : w849500 r y fun u => f u * f' u :=
  w671177.2 ⟨h.1.mul h'.1, fun u hu => mul_mem ((w671177.1 h).2 u hu) ((w671177.1 h').2 u hu)⟩
theorem w521342 (h : w849500 r y f) (h' : w849500 r y f') : w849500 r y fun u => f u - f' u :=
  w671177.2 ⟨h.1.sub h'.1, fun u hu => sub_mem ((w671177.1 h).2 u hu) ((w671177.1 h').2 u hu)⟩
theorem w324987 (h : w849500 r y f) (k : ℕ) : w849500 r y fun u => f u ^ k :=
  w671177.2 ⟨h.1.pow k, fun u hu => pow_mem ((w671177.1 h).2 u hu) k⟩
theorem w003121 (q : ℚ) : w849500 r y fun _ => (q : ℂ) := w671177.2 ⟨analyticOnNhd_const, fun _ _ => w250134.w058158 _ q⟩
theorem w770949 (h : w849500 r y f) (e : ∀ u ∈ v017302, f u = f' u) : w849500 r y f' :=
  w671177.2 ⟨h.1.congr (isOpen_lt continuous_const continuous_im) e, fun u hu => e u hu ▸ (w671177.1 h).2 u hu⟩
theorem w919039 {q : ℚ} (h : w383030 f q) (k : ℕ) : w383030 (fun u => f u ^ k) (k * q) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c ^ k, pow_ne_zero k hc, (h.pow k).congr fun u => ?_⟩
  rw [div_pow, ← zpow_natCast (ex _), ← w994896.w228187]; congr 2; push_cast; ring
theorem w984732 : Tendsto (fun t : ℝ => (t : ℂ) * I) atTop (comap im atTop) :=
  tendsto_comap_iff.2 (tendsto_id.congr fun t => by simp)
theorem w665481 {q : ℚ} (h : w383030 f q) (hq : 0 < q) : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 0) := by
  obtain ⟨c, -, h⟩ := h
  have h1 : Tendsto (fun t : ℝ => ex (q * (t * I))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (r := 2 * Real.pi * q) (by positivity))).congr fun t => ?_
    simp [w994896.w023310, mul_assoc]
  have := (h.comp w984732).mul h1
  rw [mul_zero] at this
  exact this.congr fun t => div_mul_cancel₀ _ (w994896.w714227 _)
theorem w633270 (h : w383030 f 0) : ∃ c, c ≠ 0 ∧ Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c) := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, (h.comp w984732).congr fun t => by simp [w994896.w287139]⟩
theorem w187736 (pu : w840114) (h : w849500 r y f) : ∃ c, Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c) := by
  by_cases h0 : ∃ u ∈ v017302, f u ≠ 0
  · obtain ⟨q, hq, a⟩ := pu d r y f h h0
    rcases hq.eq_or_lt with rfl | hq
    · exact let ⟨c, _, b⟩ := w633270 a; ⟨c, b⟩
    · exact ⟨0, w665481 a hq⟩
  · refine ⟨0, tendsto_const_nhds.congr' ((w984732.eventually w266338).mono fun t ht => ?_)⟩
    by_contra e; exact h0 ⟨_, ht, Ne.symm e⟩
end
theorem w809892 {τ : w300491 g} (h : τ.IsSymm) : sym (w074208 τ) = τ := by
  ext i j; simp only [sym, w074208, of_apply]; split_ifs
  exacts [rfl, h.apply i j]
theorem w016746 (v : w541248 g) : w074208 (sym v) = v := by ext p; simp [sym, w074208, p.2]
theorem w986046 (w110828 : w193751) {β : ℂ → w541248 g} {b : w541248 g} (h : w977758 β b) (x : w613553 g → ℚ) :
    Tendsto (fun t : ℝ => w456816 (sym (β (t * I))) x) atTop (𝓝 (w456816 (sym b) x)) :=
  (w110828 g x b h.1).continuousAt.tendsto.comp h.2

end w810138.w527224.R
