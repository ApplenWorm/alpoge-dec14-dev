import P.M23541
import P.M78420

set_option autoImplicit false
noncomputable section
namespace w581521.H.w314652
open Matrix Complex w581521.L w581521.w234091.w634216 Filter
open MvPolynomial (aeval X C)

theorem v467982 (w109143 : w810138.F.w781405) {ι : Type} [Fintype ι] {c : ι → ℂ} (a : ∀ i, IsIntegral ℚ (c i)) (φ : ℂ →ₗ[ℚ] ℚ) {l : ι → ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, l ⬝ᵥ (σ ∘ c) = 0) : l ⬝ᵥ (fun i => φ (c i)) = 0 := by
  obtain ⟨f, hf⟩ : ∃ f : Polynomial ℚ, ∀ i, c i ∈ f.rootSet ℂ := ⟨∏ i, minpoly ℚ (c i), fun i =>
    (Polynomial.mem_rootSet_of_ne (Finset.prod_ne_zero_iff.2 fun i _ => minpoly.ne_zero (a i))).2 (by
      rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval _ _))⟩
  have := IntermediateField.adjoin_rootSet_isSplittingField (L := ℂ) (p := f) (IsAlgClosed.splits _)
  replace hf := fun i => IntermediateField.subset_adjoin ℚ _ (hf i)
  generalize IntermediateField.adjoin ℚ (f.rootSet ℂ) = K at this hf
  have := Polynomial.IsSplittingField.finiteDimensional K f
  have := Normal.of_isSplittingField (E := K) f
  have : IsGalois ℚ K := {}
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (w109143 K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  obtain ⟨b, hb⟩ := ((Algebra.traceForm ℚ K).toDual (traceForm_nondegenerate ℚ K)).surjective (φ ∘ₗ K.val.toLinearMap)
  rw [show (fun i => (φ (c i) : ℂ)) = ∑ τ : K ≃ₐ[ℚ] K, (τ b : ℂ) • (s τ ∘ c) from funext fun i => by
    have := congrArg (algebraMap K ℂ) (trace_eq_sum_automorphisms (K := ℚ) (b * ⟨c i, hf i⟩))
    rw [show Algebra.trace ℚ K (b * ⟨c i, hf i⟩) = φ (c i) from LinearMap.congr_fun hb ⟨c i, hf i⟩, map_sum] at this
    rw [Finset.sum_apply]
    exact ((map_ratCast _ _).symm.trans this).trans (Finset.sum_congr rfl fun τ _ => by
      rw [map_mul, map_mul]; exact congrArg _ (hs τ ⟨c i, hf i⟩).symm), dotProduct_sum]
  exact Finset.sum_eq_zero fun τ _ => by rw [dotProduct_smul, h, smul_zero]

abbrev w340002 := algebraicClosure ℚ ℂ
abbrev w011396 (R : Type) [CommRing R] {n : ℕ} (a : w295602 n ℤ) : w295602 n R := fun i => a i
theorem w844245 {Ω τ : Type} [Finite τ] (𝓛 : Filter Ω) (O : Ω → ValuationSubring ℂ) (pt : Ω → τ → ℂ)
    (h1 : ∀ N : ℕ, 0 < N → ∀ᶠ ω in 𝓛, (O ω).valuation N = 1) (h2 : ∀ ω t, pt ω t ∈ O ω) (g : MvPolynomial τ w340002)
    (h : ∀ x : τ → w340002, (∀ f : MvPolynomial τ w340002, (∀ᶠ ω in 𝓛, (O ω).valuation (aeval (pt ω) f) < 1) → aeval x f = 0) →
      aeval x g = 0) : ∀ᶠ ω in 𝓛, (O ω).valuation (aeval (pt ω) g) < 1 := by
  have it : ∀ f : MvPolynomial τ w340002, ∀ᶠ ω in 𝓛, aeval (pt ω) f ∈ O ω := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨N, w314287, k⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 a.2)).exists_integral_multiple
      refine (h1 _ (Int.natAbs_pos.2 w314287)).mono fun ω e => ?_
      obtain ⟨b, hb⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O ω) (K := ℂ)).1 k.tower_top
      have v := (O ω).valuation_le_one b
      rw [show (b : ℂ) = _ from hb, zsmul_eq_mul, map_mul, show (O ω).valuation N = 1 by
        rcases Int.natAbs_eq N with q | q <;> rw [q] <;> simp only [Int.cast_neg, Int.cast_natCast, Valuation.map_neg, e],
        one_mul] at v
      rw [MvPolynomial.aeval_C]
      exact ((O ω).valuation_le_one_iff _).1 v
    | add p q a b => exact (a.and b).mono fun ω e => by rw [map_add]; exact add_mem e.1 e.2
    | mul_X p t a => exact a.mono fun ω e => by rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem e (h2 ω t)
  let J : Ideal (MvPolynomial τ w340002) :=
    { carrier := {f | ∀ᶠ ω in 𝓛, (O ω).valuation (aeval (pt ω) f) < 1}
      add_mem' := fun a b => (Eventually.and a b).mono fun ω e => by
        rw [map_add]; exact Valuation.map_add_lt _ e.1 e.2
      zero_mem' := Eventually.of_forall fun ω => by rw [map_zero, map_zero]; exact zero_lt_one
      smul_mem' := fun c f a => (Eventually.and a (it c)).mono fun ω e => by
        rw [smul_eq_mul, map_mul, map_mul]
        exact (mul_le_of_le_one_left' (((O ω).valuation_le_one_iff _).2 e.2)).trans_lt e.1 }
  have := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  obtain ⟨m, hm⟩ := (MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := w340002) J).le h
  exact Eventually.mono hm fun ω e => not_le.1 fun k => e.not_ge (by rw [map_pow, map_pow]; exact one_le_pow₀ k)

variable {D : w063846} {w w' : w427199 D.n ℂ}
theorem v122109 (w109143 : w810138.F.w781405) (al : ∀ i j, IsIntegral ℚ (w i j)) (e : w * w' = 1) (a : w954675 D.L w)
    (f : ∀ b : w295602 D.n ℤ, (∀ x ∈ D.X, ad D.L ℝ x *ᵥ w729349 (w684624 b) = 0) → w *ᵥ w011396 ℂ b = w011396 ℂ b)
    (k : ∀ σ : ℂ ≃+* ℂ, w247873 D (w.map σ)) : w = 1 := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  have s : v337716 (Pi.single j 1 : w295602 D.n ℝ) = Pi.single j 1 := funext fun k => by
    simp [v337716, Pi.single_apply, apply_ite ofReal]
  obtain ⟨c, hc⟩ : ∃ c, c = w *ᵥ Pi.single j 1 - Pi.single j 1 := ⟨_, rfl⟩
  have c1 : ∀ i, c i = (w - 1) i j := fun i => by simp [hc, Pi.single_apply, one_apply]
  have w087246 : ∀ x ∈ D.X, ad D.L ℝ x *ᵥ w729349 (φ ∘ c) = 0 := fun x m => funext fun i => ofReal_injective
    ((congrFun (w427907 x _) i).symm.trans (v467982 w109143 (fun i => by
      rw [c1, Matrix.sub_apply, one_apply]
      exact (al i j).sub (by split_ifs; exacts [isIntegral_one, isIntegral_zero])) φ fun σ => by
        have := triv (w883293 σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr a))
          ((map_mul σ.mapMatrix w w').symm.trans (by rw [e, map_one])) (k σ) (Pi.single j 1) m
        rw [s, show _ - _ = σ ∘ c from funext fun i => by simp [hc, Pi.single_apply, apply_ite σ]] at this
        exact congrFun this i))
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (φ ∘ c)
  choose b hd using hd
  replace hd : w684624 b = (d : ℚ) • (φ ∘ c) := funext fun i => (hd i).trans (zsmul_eq_mul _ _)
  have w747348 : ∀ x ∈ D.X, ad D.L ℝ x *ᵥ w729349 (w684624 b) = 0 := fun x m => by
    rw [hd, show w729349 (_ • _) = ((d : ℚ) : ℝ) • w729349 (φ ∘ c) from funext fun i => Rat.cast_mul _ _, mulVec_smul, w087246 x m, smul_zero]
  have w583709 : c ⬝ᵥ w825663 D.L ℂ *ᵥ w011396 ℂ b = 0 := by
    rw [hc, sub_dotProduct, sub_eq_zero, ← vecMul_transpose, ← dotProduct_mulVec]
    refine (congrArg (fun z => _ ⬝ᵥ wᵀ *ᵥ _ *ᵥ z) (f b w747348).symm).trans ?_
    rw [mulVec_mulVec, mulVec_mulVec, a.w825663 e]
  have w462446 : (φ ∘ c) ⬝ᵥ w825663 D.L ℚ *ᵥ w684624 b = 0 := by
    rw [← map_zero φ, ← w583709, dotProduct, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← smul_eq_mul, Function.comp_apply, ← map_smul, Rat.smul_def, mul_comm]
    simp [w825663, w684624, mulVec, dotProduct]
  rw [hd, mulVec_smul, dotProduct_smul, smul_eq_zero_iff_right (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0))] at w462446
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  rw [← c1]
  refine Rat.cast_eq_zero.1 (congrFun (by_contra fun z => (w429658 w253539 (w := w729349 (φ ∘ c)) z).ne ?_) i)
  rw [w087246 _ w253539, mulVec_zero, smul_zero, add_zero]
  simpa [w729349, w825663, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) w462446

section
variable {n : ℕ}
abbrev w529675 (n : ℕ) := Bool × Fin n × Fin n
def w355409 {R : Type} (x : w529675 n → R) (b : Bool) : w427199 n R := of fun i j => x (b, i, j)
def v139598 (n : ℕ) : Subring ((w529675 n → ℂ) → w427199 n ℂ) :=
  (Pi.ringHom fun x => (aeval x : MvPolynomial (w529675 n) w340002 →ₐ[w340002] ℂ).toRingHom.mapMatrix).range
theorem w753000 (b : Bool) : (w355409 · b) ∈ v139598 n := ⟨w355409 X b, funext fun _ => Matrix.ext fun _ _ => MvPolynomial.aeval_X _ _⟩
theorem w355982 {M : w427199 n ℂ} (h : ∀ i j, M i j ∈ w340002) : (fun _ => M) ∈ v139598 n :=
  ⟨of fun i j => C ⟨_, h i j⟩, funext fun _ => Matrix.ext fun _ _ => MvPolynomial.aeval_C _ _⟩
theorem w338678 (L : w148367 n) {F : (w529675 n → ℂ) → w427199 n ℂ} (h : F ∈ v139598 n) (a : w295602 n ℤ) :
    (fun x => ad L ℂ (F x *ᵥ w011396 ℂ a)) ∈ v139598 n := by
  obtain ⟨p, rfl⟩ := h
  refine ⟨ad L _ (p *ᵥ w011396 _ a), funext fun x => (w543396.w600122 _ _).trans (congrArg _ (funext fun i =>
    (RingHom.map_mulVec _ p _ i).trans (congrFun (congrArg _ (funext fun j => map_intCast _ _)) i)))⟩
theorem w301820 {Ω : Type} (𝓛 : Filter Ω) (O : Ω → ValuationSubring ℂ) (pt : Ω → w529675 n → ℂ)
    (h1 : ∀ N : ℕ, 0 < N → ∀ᶠ ω in 𝓛, (O ω).valuation N = 1) (h2 : ∀ ω t, pt ω t ∈ O ω) {G} (g : G ∈ v139598 n)
    (h : ∀ x, (∀ t, IsIntegral ℚ (x t)) → (∀ F ∈ v139598 n, (∀ᶠ ω in 𝓛, ∀ i j, (O ω).valuation (F (pt ω) i j) < 1) → F x = 0) →
      G x = 0) : ∀ᶠ ω in 𝓛, ∀ i j, (O ω).valuation (G (pt ω) i j) < 1 := by
  obtain ⟨g, rfl⟩ := g
  refine eventually_all.2 fun i => eventually_all.2 fun j => w844245 𝓛 O pt h1 h2 (g i j) fun x hx => ?_
  have e := MvPolynomial.aeval_algebraMap_apply (R := w340002) ℂ x
  refine (map_eq_zero (algebraMap w340002 ℂ)).1 ((e _).symm.trans (congrFun (congrFun (h _ (fun t => (x t).2) ?_) i) j))
  rintro _ ⟨p, rfl⟩ k
  exact Matrix.ext fun i j => (e (p i j)).trans ((congrArg _ (hx _ (k.mono fun ω c => c i j))).trans (map_zero _))
end
theorem w445243 {y : w295602 D.n ℝ} (al : ∀ i j, IsAlgebraic ℚ (D.v132842 y i j)) {δ : w473129 D.n} (g : w323984 D.L D.y₀ δ) (σ : ℂ ≃+* ℂ) (i j) :
    (D.v132842 (v089970 δ y)).map σ i j ∈ w340002 := by
  refine IsIntegral.map σ.toRingHom.toRatAlgHom (?_ : D.v132842 (v089970 δ y) i j ∈ w340002)
  rw [w957593, show v337716 (v089970 δ y) = w656176 ℂ δ *ᵥ v337716 y from (w801708 _ _).trans (congrArg (· *ᵥ _)
    (Matrix.ext fun i j => ofReal_intCast _)), w954675.v926915 (w787498 g) (w619373 _).1, w667727 (w619373 _).2, ← w957593]
  simp only [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem (intCast_mem _ _) (mem_algebraicClosure_iff.2 (al l k)))
    (intCast_mem _ _)
theorem w079735 {n : ℕ} (O : ValuationSubring ℂ) (w : w427199 n ℤ) (h : O.valuation (w.det : ℂ) = 1) : ∃ x : w529675 n → ℂ,
    (∀ t, x t ∈ O) ∧ w355409 x true = (Int.castRingHom ℂ).mapMatrix w ∧ w355409 x true * w355409 x false = 1 :=
  ⟨fun t => cond t.1 (w t.2.1 t.2.2) ((w.det : ℂ)⁻¹ * w.adjugate t.2.1 t.2.2), fun ⟨b, i, j⟩ => by
    cases b
    · exact mul_mem ((O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])) (intCast_mem _ _)
    · exact intCast_mem _ _, rfl, by
    show (Int.castRingHom ℂ).mapMatrix w * ((w.det : ℂ)⁻¹ • (Int.castRingHom ℂ).mapMatrix w.adjugate) = 1
    rw [mul_smul_comm, ← map_mul, mul_adjugate, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ, inv_smul_smul₀
      fun z => zero_ne_one ((map_zero _).symm.trans ((congrArg _ z.symm).trans h))]⟩
theorem v017346 {Ω ι : Type} (O : Ω → ValuationSubring ℂ) (P : ι → Ω → Prop) : ∃ 𝓛 : Filter Ω, ∀ A : Ω → Prop, (∀ᶠ ω in 𝓛, A ω) ↔
    ∃ (N : ℕ) (Δ : Finset ι), 0 < N ∧ ∀ ω, (O ω).valuation N = 1 → (∀ δ ∈ Δ, P δ ω) → A ω := by
  classical
  exact ⟨{
    sets := {A | ∃ (N : ℕ) (Δ : Finset ι), 0 < N ∧ ∀ ω, (O ω).valuation N = 1 → (∀ δ ∈ Δ, P δ ω) → ω ∈ A}
    univ_sets := ⟨1, ∅, one_pos, fun _ _ _ => trivial⟩
    sets_of_superset := fun ⟨N, Δ, p, h⟩ s => ⟨N, Δ, p, fun ω a b => s (h ω a b)⟩
    inter_sets := fun ⟨N, Δ, p, h⟩ ⟨N', Δ', p', h'⟩ => ⟨N * N', Δ ∪ Δ', mul_pos p p', fun ω a b => by
      have l : ∀ N : ℕ, (O ω).valuation N ≤ 1 := fun N => ((O ω).valuation_le_one_iff _).2 (natCast_mem _ N)
      rw [Nat.cast_mul, map_mul] at a
      exact ⟨h ω (eq_one_of_one_le_mul_left (l N) (l N') a.ge) fun δ c => b δ (Finset.mem_union_left _ c),
        h' ω (eq_one_of_one_le_mul_right (l N) (l N') a.ge) fun δ c => b δ (Finset.mem_union_right _ c)⟩⟩ },
    fun _ => Iff.rfl⟩

theorem v537254 (w109143 : w810138.F.w781405) (lv : F.w249175) (bs : w006228) : w170018 := by
  intro _ _ ch w156992 w001209 D y m al
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  have g := fun δ : D.w499190 3 => (((lv D 3).1 _).1 δ.2).1
  let Ω := {p : ValuationSubring ℂ × w427199 D.n ℤ // p.1.valuation (p.2.det : ℂ) = 1 ∧
    (∀ a i j, p.1.valuation ((p.2 * ad D.L ℤ a - ad D.L ℤ (p.2 *ᵥ a) * p.2) i j : ℂ) < 1) ∧
    ∀ a, (∀ x ∈ D.X, ad D.L ℝ x *ᵥ w729349 (w684624 a) = 0) → ∀ i, p.1.valuation ((p.2 *ᵥ a - a) i : ℂ) < 1}
  obtain ⟨𝓛, hL⟩ := v017346 (Ω := Ω) (·.1.1) fun (δ : D.w499190 3) ω => ∀ (σ : ℂ ≃+* ℂ) i j, ω.1.1.valuation
    (((1 - (D.v132842 (v089970 δ.1 y)).map σ) * ω.1.2.map (Int.cast : ℤ → ℂ) * (D.v132842 (v089970 δ.1 y)).map σ : w427199 D.n ℂ) i j) < 1
  choose pt p0 p1 p2 using fun ω : Ω => w079735 ω.1.1 ω.1.2 ω.2.1
  have mv : ∀ (W : w427199 D.n ℤ) a, (Int.castRingHom ℂ).mapMatrix W *ᵥ w011396 ℂ a = w011396 ℂ (W *ᵥ a) := fun W a =>
    funext fun i => ((Int.castRingHom ℂ).map_mulVec W a i).symm
  have az : ∀ a, ad D.L ℂ (w011396 ℂ a) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ a) := fun a =>
    (w543396.w600122 (Int.castRingHom ℂ) a).symm
  have w912599 : ∀ W : w427199 D.n ℤ, (fun _ => (Int.castRingHom ℂ).mapMatrix W) ∈ v139598 D.n := fun W =>
    w355982 fun i j => intCast_mem _ (W i j)
  refine ((hL _).1 (w301820 𝓛 (·.1.1) pt (fun N p => (hL _).2 ⟨N, ∅, p, fun _ a _ => a⟩) p0
    (sub_mem (w753000 true) (one_mem _)) fun x x1 us => sub_eq_zero.2 (v122109 w109143 (w := w355409 x true) (w' := w355409 x false)
      (fun i j => x1 _) (sub_eq_zero.1 (us _ (sub_mem (mul_mem (w753000 true) (w753000 false)) (one_mem _))
        (.of_forall fun ω i j => ?_))) (fun z => ?_) (fun a c => funext fun i => ?_) fun σ =>
          w994363 ch w156992 (S := Set.range fun δ : D.w499190 3 => v089970 δ.1 y) (Set.range_subset_iff.2 fun δ => (g δ).2.le ⟨y, m, rfl⟩)
            (fun P k => (w001209 D 3 _ θ 𝒯 three_pos dvd_rfl b).1 y m P fun γ c => k _ ⟨⟨γ, c⟩, rfl⟩)
            (Set.forall_mem_range.2 fun δ => ?_)))).imp fun N => Exists.imp fun Δ => And.imp_right
              fun h O w a c1 c2 w915672 k i j => ?_
  rotate_right
  · have := h ⟨(O, w), c1, c2, w915672⟩ a k i j
    simp only [Pi.sub_apply, Pi.one_apply, p1] at this
    rwa [← map_one (Int.castRingHom ℂ).mapMatrix, ← map_sub] at this
  · simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, p2, sub_self, Matrix.zero_apply, map_zero, zero_lt_one]
  · have w780697 : ∀ a, w355409 x true * ad D.L ℂ (w011396 ℂ a) = ad D.L ℂ (w355409 x true *ᵥ w011396 ℂ a) * w355409 x true := fun a => by
      rw [az]
      refine sub_eq_zero.1 (us _ (sub_mem (mul_mem (w753000 true) (w912599 _)) (mul_mem (w338678 D.L (w753000 true) a) (w753000 true)))
        (.of_forall fun ω i j => ?_))
      simp only [Pi.sub_apply, Pi.mul_apply, p1, mv, az]
      rw [← map_mul, ← map_mul, ← map_sub]
      exact ω.2.2.1 a i j
    have s : ∀ i, (Pi.single i 1 : w295602 D.n ℂ) = w011396 ℂ (Pi.single i 1) := fun i => funext fun k => by
      simp only [w011396, Pi.single_apply]; split_ifs <;> simp
    rw [pi_eq_sum_univ' z]
    simp only [w963047, w758509, mulVec_sum, mulVec_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
    simp only [s, w780697]
  · refine sub_eq_zero.1 (congrFun (congrFun (us _ (sub_mem (mul_mem (w753000 true) (w912599 (of fun i _ => a i)))
      (w912599 (of fun i _ => a i))) (.of_forall fun ω i j => ?_)) i) i)
    simp only [Pi.sub_apply, Pi.mul_apply, p1]
    rw [← map_mul, ← map_sub]
    exact ω.2.2.2 a c i
  · have q := w355982 (w445243 al (g δ) σ.symm)
    have := congrArg σ.mapMatrix (us _ (mul_mem (mul_mem (sub_mem (one_mem _) q) (w753000 true)) q)
      ((hL _).2 ⟨1, {δ}, one_pos, fun ω _ k i j => by
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, p1]
        exact k δ (Finset.mem_singleton_self δ) σ.symm i j⟩))
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, map_mul, map_sub, map_one, map_zero] at this
    rwa [show σ.mapMatrix ((D.v132842 (v089970 δ.1 y)).map σ.symm) = D.v132842 (v089970 δ.1 y) from σ.mapMatrix.apply_symm_apply _] at this

end w581521.H.w314652
