import P.M64287
import P.M10160
import P.M95035
import P.M83427

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.E.w344946
open Matrix Module w581521.L w581521.Top.U NumberField
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {L : w148367 n} {L' : w148367 m} {ε : w427199 n F}
  {P : Matrix (Fin n) (Fin m) F}

theorem w310194 (f : F →+* ℝ) (A : Matrix (Fin m) (Fin k) ℚ) : (w246276 F A).map f = w246276 ℝ A := Matrix.ext fun _ _ => map_ratCast f _
theorem w540021 (f : F →+* ℝ) (l : w949582 L' L P) : w949582 L' L (P.map f) := fun y => by
  have e : ∀ i, P.map f * w447472 L' ℝ (Pi.single i 1) = w447472 L ℝ (P.map f *ᵥ Pi.single i 1) * P.map f := fun i => by
    have := congrArg (·.map f) (l (Pi.single i 1))
    simp only [Matrix.map_mul, w600122, w101144] at this
    rwa [show f ∘ Pi.single i 1 = Pi.single i 1 from funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]] at this
  rw [w945512, w945512, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem w018793 [IsTotallyReal F] : ∃ ρ : (F →ₐ[ℚ] ℂ) → F →+* ℝ, ∀ x, (Algebra.trace ℚ F x : ℝ) = ∑ τ, ρ τ x :=
  ⟨fun τ => (IsTotallyReal.complexEmbedding_isReal τ.toRingHom).embedding, fun x => Complex.ofReal_injective (by
    simp only [Complex.ofReal_sum, ComplexEmbedding.IsReal.coe_embedding_apply, Complex.ofReal_ratCast]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := x))⟩
theorem v574918.v749107 [IsTotallyReal F] (h : v574918 L ε P) (l : w949582 L' L P) {ι : Matrix (Fin m) (Fin n) ℚ} (e : P * w246276 F ι = ε)
    {y : w295602 n ℝ} (p : y ∈ w715738 L) : w246276 ℝ ι *ᵥ y ∈ w715738 L' := by
  obtain ⟨ρ, hρ⟩ := w018793 (F := F)
  have key : ∀ f : F →+* ℝ, P.map f * ad L' ℝ (w246276 ℝ ι *ᵥ y) = ad L ℝ y * P.map f := fun f => by
    have c : ε.map f ∈ w344946.v325187 L ℝ := w062211 fun x => by
      rw [← w310194 f, ← Matrix.map_mul, ← Matrix.map_mul, ← w824640, w327887.1 h.cf]
    rw [w540021 f l, mulVec_mulVec, ← w310194 f, ← Matrix.map_mul, e, w112261 c, w327887.1 c, Matrix.mul_assoc, ← Matrix.map_mul, h.v062926]
  have w857491 : ∀ (f : F →+* ℝ) (s : ℕ), P.map f * ad L' ℝ (w246276 ℝ ι *ᵥ y) ^ s = ad L ℝ y ^ s * P.map f := fun f s => by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, key, pow_succ, Matrix.mul_assoc]
  have kl : w825663 L' ℝ = ∑ τ, (P.map (ρ τ))ᵀ * w825663 L ℝ * P.map (ρ τ) := Matrix.ext fun i j => by
    have := h.v324100 l (Pi.single i 1) (Pi.single j 1)
    rw [w480835, w480835, mulVec_single_one, mulVec_single_one, mulVec_single_one, single_one_dotProduct] at this
    rw [Matrix.sum_apply, show w825663 L' ℝ i j = ((w825663 L' ℚ).col j i : ℚ) from (Rat.cast_intCast _).symm, this, hρ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Matrix.mul_assoc]
    simp [mul_apply, mulVec, dotProduct, w825663]
  have d : (w825663 L' ℝ).det ≠ 0 := fun z => h.det l p ((Int.cast_det (w825663 L' ℤ)).symm.trans
    (Int.cast_eq_zero.2 (Int.cast_eq_zero.1 ((Int.cast_det (R := ℝ) (w825663 L' ℤ)).trans z))))
  have w828903 : ∀ u, (∀ τ, P.map (ρ τ) *ᵥ u = 0) → u = 0 := fun u z => eq_zero_of_mulVec_eq_zero d (by
    rw [kl, sum_mulVec]
    exact Finset.sum_eq_zero fun τ _ => by rw [← mulVec_mulVec, z, mulVec_zero])
  refine ⟨ext_iff_mulVec.2 fun v => sub_eq_zero.1 (w828903 _ fun τ => ?_), ?_⟩
  · rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, w857491, p.1, Matrix.mul_neg, key, Matrix.neg_mul, sub_self]
  have q : -(w825663 L' ℝ * (1 + (2 : ℝ) • ad L' ℝ (w246276 ℝ ι *ᵥ y) ^ 2)) =
      ∑ τ, (P.map (ρ τ))ᴴ * -(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2)) * P.map (ρ τ) := by
    rw [kl, Matrix.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_add (P.map _),
      Matrix.mul_smul, w857491, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  rw [q]
  refine posDef_iff_dotProduct_mulVec.2 ⟨(posSemidef_sum _ fun τ _ => p.2.posSemidef.conjTranspose_mul_mul_same _).1, fun u u0 => ?_⟩
  obtain ⟨τ, hτ⟩ := not_forall.1 (mt (w828903 u) u0)
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun τ _ => (p.2.posSemidef.conjTranspose_mul_mul_same _).dotProduct_mulVec_nonneg u)
    ⟨τ, Finset.mem_univ _, ?_⟩
  have := p.2.dotProduct_mulVec_pos hτ
  rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
theorem v574918.v407895 (h : v574918 L ε P) : ∃ ω : F →+* w427199 m ℚ, ∀ f, P * w246276 F (ω f) = f • P := by
  choose ω e using fun f : F => h.w268028 (f • P)
  simp only [Matrix.mul_smul, h.v062926] at e
  exact ⟨⟨⟨⟨ω, h.w376731 (by rw [e, one_smul, w568596, Matrix.mul_one])⟩, fun a b => h.w376731 (by
      rw [e, w675402, ← Matrix.mul_assoc, e, Matrix.smul_mul, e, smul_smul])⟩, h.w376731 (by rw [e, zero_smul, w757076, Matrix.mul_zero]),
    fun a b => h.w376731 (by
      rw [e, show w246276 F (ω a + ω b) = w246276 F (ω a) + w246276 F (ω b) from Matrix.ext fun _ _ => Rat.cast_add _ _, Matrix.mul_add, e, e,
        add_smul])⟩, e⟩
theorem w801258 {D : w063846} (w253539 : D.y₀ ≠ 0) (c : ∀ a ∈ v325187 D.L ℚ, a ≠ 0 → ∃ b, a * b = 1) : W.v699051 D := ⟨w253539, fun U s => by
  obtain ⟨N, v, p⟩ := w689488 (U := U) ⟨mem_connectedComponentIn D.mem, fun x _ => s x, fun x a => w990276.2 fun φ => by
    rw [w194913]; exact s _ x a⟩
  obtain ⟨w314287, q⟩ := w234091.w571171.1 p
  have m : w234091.w277309 v ∈ v325187 D.L ℚ := w327887.2 fun z => ext_iff_mulVec.2 fun a => sub_eq_zero.1 (w234091.w997667 p ⟨?_, ?_⟩)
  rotate_left
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (q _).1 (s z _ (q a).1)
  · have : (w234091.w277309 v * ad D.L ℚ z) *ᵥ a - (ad D.L ℚ z * w234091.w277309 v) *ᵥ a = ad D.L ℚ z *ᵥ ((N : ℚ) • (1 : w427199 D.n ℚ) - w234091.w277309 v) *ᵥ a -
        ((N : ℚ) • (1 : w427199 D.n ℚ) - w234091.w277309 v) *ᵥ ad D.L ℚ z *ᵥ a := by
      simp only [sub_mulVec, mulVec_sub, smul_mulVec, mulVec_smul, one_mulVec, ← mulVec_mulVec]
      abel
    rw [this]
    refine sub_mem (w234091.w502014.2 fun x b => ?_) (q _).2
    rw [w234091.v027078, w519622]
    exact neg_eq_zero.2 (w234091.w502014.1 (q a).2 _ (s z x b))
  by_cases z : w234091.w277309 v = 0
  · refine .inl (le_bot_iff.1 fun x a => w234091.w997667 p ⟨a, ?_⟩)
    have := (q x).2
    rw [z, sub_zero, smul_mulVec, one_mulVec] at this
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 w314287.ne')).1 this
  · obtain ⟨b, e⟩ := c _ m z
    exact .inr (top_le_iff.1 fun x _ => by rw [← one_mulVec x, ← e, ← mulVec_mulVec]; exact (q _).1)⟩

theorem v044035 [IsTotallyReal F] {D₀ : w063846} (s : W.v699051 D₀) (j : w427199 D₀.n ℚ → F) (w630743 : j 1 = 1)
    (w917220 : ∀ a ∈ W.w137743 D₀, ∀ b ∈ W.w137743 D₀, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) :
    ∃ (D : w063846) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (ω : F →+* w427199 D.n ℚ), W.v699051 D ∧ D.n ≤ D₀.n * finrank ℚ F ∧
      W.w748115 D₀ D ι 1 X ∧ X ≤ ((discr F).natAbs * (w825663 D₀.L ℤ).det.natAbs) ^ D.n ∧ Set.range ω = W.w137743 D ∧
      (∀ a ∈ W.w137743 D₀, ι * a = ω (j a) * ι) ∧
      Set.range w684624 = (Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : w295602 D₀.n ℤ), v = ω b *ᵥ ι *ᵥ w684624 x} : Set (w295602 D.n ℚ)) := by
  obtain ⟨ε, c, id, ε0, e1, e2⟩ := v252668 s j w630743 fun a u b v => w917220 a (w327887.1 u) b (w327887.1 v)
  obtain ⟨m, P, hm, h⟩ := w502884 c id
  obtain ⟨L', l⟩ := h.v056009
  obtain ⟨ω, hω⟩ := h.v407895
  obtain ⟨ι, hι⟩ := h.w042993 (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ w715738 D₀.L) => h.v749107 l hι p
  have gen : ∀ f x, P *ᵥ w972854 F (ω f *ᵥ w277309 ι *ᵥ x) = ε *ᵥ (f • w972854 F x) := fun f x => by
    rw [← w172034, ← w172034, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have w685942 : ∀ x w, P *ᵥ w972854 F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ w277309 ι *ᵥ Pi.single i 1 := fun x w q => h.w115801 (by
    rw [show w972854 F (∑ i, ω (w i) *ᵥ w277309 ι *ᵥ Pi.single i 1) = ∑ i, w972854 F (ω (w i) *ᵥ w277309 ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [w972854, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, w480835])
  have dq := fun x => w685942 x (P *ᵥ w972854 F x) (by rw [mulVec_mulVec, h.v062926])
  have w653472 : ∀ x, P * w246276 F (ad L' ℚ (w277309 ι *ᵥ x)) = w246276 F (ad D₀.L ℚ x) * P := fun x => by
    rw [← w824640, l, ← w172034, mulVec_mulVec, hι, h.w382864, w824640]
  have w168457 : ∀ x, w277309 ι * ad D₀.L ℚ x = ad L' ℚ (w277309 ι *ᵥ x) * w277309 ι := fun x => h.w376731 (by
    rw [w675402, w675402, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w653472, Matrix.mul_assoc _ P, hι, ← w824640, w327887.1 c])
  have ker := (s.2 (LinearMap.ker (w277309 ι).mulVecLin) fun x y (e : w277309 ι *ᵥ y = 0) => show w277309 ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, w168457, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show w277309 ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        w757076, Matrix.mul_zero])
  have w138154 : ∀ f, ω f ∈ v325187 L' ℚ := fun f => w327887.2 fun z => h.w376731 (by
    rw [w675402, w675402, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, ← w824640, Matrix.smul_mul, l, Matrix.mul_assoc, hω, Matrix.mul_smul])
  have w481399 : ∀ ψ ∈ v325187 L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * w246276 F (ψ * w277309 ι) ∈ v325187 D₀.L F := w062211 fun x => by
      rw [Matrix.mul_assoc, ← w675402, Matrix.mul_assoc, w168457, ← Matrix.mul_assoc ψ, w327887.1 a, Matrix.mul_assoc, w675402,
        ← Matrix.mul_assoc, w653472, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ b
    rw [w155052 D₀.mem b c, ← Matrix.mul_assoc, h.v062926, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← w675402] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, w155052 (pt _ D₀.mem) (w138154 t) (w138154 _), w155052 (pt _ D₀.mem) a (w138154 _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.w376731 q, ← mulVec_mulVec]
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, w277309 ι, (w825663 L' ℤ).det.natAbs, ω, w801258 (fun z => s.1 ?_) fun a u z => ?_, hm,
    ⟨⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, w168457, fun y a => w066167 pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, h.bound l D₀.mem, Set.ext fun ψ => ⟨?_, fun a => w481399 ψ (w327887.2 a)⟩, fun a u => h.w376731 ?_,
    Set.Subset.antisymm ?_ ?_⟩
  · have : D₀.y₀ ∈ w398963 ((⊥ : w508236 m).comap (w277309 ι).mulVecLin) := w034229.2 ((show w343542 (w277309 ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (w934931 (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := w481399 a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, w327887.1 (w138154 _), rfl⟩
  · rintro ⟨f, rfl⟩
    exact w327887.1 (w138154 f)
  · rw [w675402, w675402, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, Matrix.smul_mul, hι, ← e1 a (w327887.2 u),
      w155052 D₀.mem c (w413334 (w327887.2 u))]
  · rintro _ ⟨x, rfl⟩
    obtain ⟨P₀, q⟩ := h.int
    rw [w685942 (w684624 x) (w974190 F ∘ (P₀ *ᵥ fun i => x i)) (by
      rw [w101144, mulVec_mulVec, ← q]
      exact congrArg _ (funext fun i => (Rat.cast_intCast _).trans (map_intCast (w974190 F) _).symm))]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, Pi.single i 1, by rw [w360149]; rfl⟩
  · refine (Submodule.span_le (p := LinearMap.range ((Int.castAddHom ℚ).compLeft (Fin m)).toIntLinearMap)).2 ?_
    rintro _ ⟨b, x, rfl⟩
    obtain ⟨x', q⟩ := h.w069986 fun i => b * (x i : 𝓞 F)
    refine ⟨x', h.w115801 (q.trans (Eq.trans (congrArg _ (funext fun i => ?_)) (gen b (w684624 x)).symm))⟩
    simp [w972854, w684624]

theorem w081949 : w424432 := fun D₀ s f => ⟨((w825663 D₀.L ℤ).det.natAbs + 1) * (D₀.n * f), fun F _ _ j hf w630743 w917220 => by
  obtain ⟨D, ι, X, ω, a, b, c, d, e⟩ := v044035 s j w630743 w917220
  have b' : D.n ≤ D₀.n * f := b.trans (Nat.mul_le_mul_left _ (by convert hf))
  refine ⟨D, ι, X, ω, a, b'.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), c, d.trans ?_, e⟩
  rw [pow_mul, pow_succ']
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
    (Nat.pow_le_pow_right (by positivity) b')⟩

end w581521.E.w344946
