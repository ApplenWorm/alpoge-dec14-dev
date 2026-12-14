import P.M55303

namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry Module NumberField Height v861911 w919280

namespace v174840
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem v231634 {z : X} (h : w784698 z f) (h' : w784698 z g) : w784698 z (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

theorem v212005 {z : X} (h : w784698 z f) (n : ℕ) : w784698 z (f ^ n) :=
  ⟨pow_ne_zero n h.1, pow_mem h.2.1 n, by rw [← inv_pow]; exact pow_mem h.2.2 n⟩

theorem w289981 (h : v230335 p f a) (h' : v230335 p g b) : v230335 p (f * g) (a * b) := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨v, rfl, rfl⟩ := h'
  exact ⟨u * v, map_mul _ _ _, map_mul _ _ _⟩

theorem w797314 (h : v230335 p f a) (n : ℕ) : v230335 p (f ^ n) (a ^ n) := by
  obtain ⟨u, rfl, rfl⟩ := h
  exact ⟨u ^ n, map_pow _ _ _, map_pow _ _ _⟩

theorem w092835 (h : f ∈ w461946 (v586620 p)) : ∃ a, v230335 p f a :=
  let ⟨u, hu⟩ := h
  ⟨_, u, hu, rfl⟩

theorem w139333 (hV : w189488) (h : w784698 (v586620 p) f) : ∃ a ≠ 0, v230335 p f a := by
  obtain ⟨φ, h1, h2⟩ := (hV X L p).1
  exact ⟨_, (h2 ⟨f, h.2.1⟩).2 h, (h1 _ _).2 ⟨_, rfl⟩⟩

theorem small (hP : w064392) (Φ : w945100) (n N : ℕ) (S : Set Φ.K) (hS : S.Finite) (h : Φ.w606679 n) :
    ∃ c : ℕ, w926301 Φ n N fun {E} _ _ φ x H => ∀ f ∈ S, ∀ α, v230335 (x.1 ≫ φ.i) f α →
      logHeight₁ α ≤ c * (H + finrank ℚ E) := by
  choose c hc using fun f => hP Φ n N f h
  refine ⟨hS.toFinset.sup c, fun E _ _ φ x y H h1 h2 h3 h4 h5 f hf α hα =>
    (hc f E φ x y H h1 h2 h3 h4 h5 α hα).trans ?_⟩
  have : c f ≤ hS.toFinset.sup c := Finset.le_sup (hS.mem_toFinset.2 hf)
  gcongr

theorem w289564 {K : Type} [Field K] [Algebra K L] {S S' : Set L} (h : S ⊆ S') {m : ℕ} {s : L} {z : L × L × K} :
    w748591 S m s z → w748591 S' m s z :=
  Or.imp (fun t => ⟨h t.1, h t.2.1, h t.2.2⟩) fun t => ⟨h t.1, h t.2.1, h t.2.2⟩

end v174840
open v174840

theorem w475080 : w756746 := by
  classical
  intro hK hP hE hA hC Φ ν ν' s r k n N₀ ha hm hs
  obtain ⟨cf, cl, hf⟩ := hE Φ
  choose O j hO hj hreg using hK.w104341 Φ.X ν ν' Φ.v222264 s r k cl hs
  obtain ⟨m₁, hm₁, μ, y, W, V, η, hW, hη⟩ := hA Φ.tow919280 Φ.v222264 Φ.f O cl cf ha hO
  obtain ⟨μ', U, P, hU, hcell⟩ := hC Φ
  let pull : ∀ j, (P j).A → Φ.K := fun j a => Φ.X.presheaf.germ (Φ.π ⁻¹ᵁ (P j).V) _ ((P j).le (P j).mem)
    (Φ.π.appLE (P j).V _ le_rfl a)
  obtain ⟨c, hc⟩ := small hP Φ n N₀ (Set.range (fun i => Φ.f (y i)) ∪ ⋃ j, pull j '' (P j).g)
    ((Set.finite_range _).union (Set.finite_iUnion fun j => (P j).finite.image _)) hm
  refine ⟨(μ + 1) * c, fun m₀ => ?_⟩
  obtain ⟨m, hmm⟩ : ∃ m, m = m₁ * (m₀ + 1) := ⟨_, rfl⟩
  have hm0 : m₀ < m := by nlinarith
  choose S hS hS' using fun j => (hcell j).2 m (by omega)
  have hunit : ∀ i, ∀ z ∈ W i, w784698 z (η i ^ (m₀ + 1) / Φ.v222264 z ^ m) := fun i z hz => by
    rw [hmm, pow_mul, ← div_pow]
    exact v212005 ((hη i).2.2.2.1 z hz).1 _
  have w307406 : ∀ i z, Φ.π z ∈ V i → η i ^ (m₀ + 1) * Φ.f (y i) / (Φ.v222264 z ^ m * Φ.f z) ∈ w461946 z := fun i z hz => by
    rw [hmm, pow_mul, mul_div_mul_comm, ← div_pow, pow_succ, mul_assoc]
    exact mul_mem (pow_mem ((hη i).2.2.2.2 z hz).1 _) ((hη i).2.2.2.2 z hz).2
  obtain ⟨N₁, hN⟩ := hK.w240542 Φ.tow919280 _ _ W V U
    (fun i => Set.range fun i' => s i' ^ m / (r (j (y i)) ^ m * (η i ^ (m₀ + 1)) ^ k))
    (fun i j => S j (η i ^ (m₀ + 1) * Φ.f (y i))) hW hU
    (fun i => ⟨(hη i).2.1, (hη i).2.2.1, Set.finite_range _, by
      rintro _ ⟨i', rfl⟩ z hz
      exact hreg _ z ((hη i).1 hz) m _ i' (hunit i z hz)⟩)
    fun i j => ⟨(hcell j).1, (hS' j _).1, fun f hf z hz => (hS' j _).2 z hz.1 (w307406 i z hz.2) hf⟩
  choose M N' hM using fun j => hS j N₁
  refine ⟨m, hm0, ∑ j, M j, N₁ * ∏ j, N' j, fun E _ _ φ x y₀ H h1 h2 h3 h4 h5 a b ha hb => ?_⟩
  replace hc := hc E φ x y₀ H h1 h2 h3 h4 h5
  have ht : (x.1 ≫ φ.i) ≫ Φ.π = φ.t := by
    rw [Category.assoc, φ.isPullback.w, ← Category.assoc, x.2, Category.id_comp]
  have hq : φ.q ≫ Φ.π = spec (algebraMap E φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
    rw [ht, Category.assoc, φ.isPullback.w, ← Category.assoc, (hK.w207791 E φ.C).1]
  have hw : v586620 (x.1 ≫ φ.i) = φ.i x.v903378 := Scheme.Hom.comp_apply _ _ _
  have hπ : ∀ z, Φ.π (φ.i z) = v586620 φ.t := fun z => by
    rw [← Scheme.Hom.comp_apply, φ.isPullback.w, Scheme.Hom.comp_apply]
    exact congrArg _ ((inferInstance : Subsingleton (PrimeSpectrum E)).elim _ _)
  have hgen : φ.i (genericPoint φ.C.X) ∉ Set.range Φ.z := fun h => h2
    (((genericPoint_specializes x.v903378).map φ.i.continuous).mem_closed Φ.z.isClosedEmbedding.isClosed_range h)
  have h0 : 0 ≤ (c : ℝ) * (H + finrank ℚ E) := by positivity
  have hle : (c : ℝ) * (H + finrank ℚ E) ≤ ((μ + 1) * c : ℕ) * (H + finrank ℚ E) := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) μ) h0
    push_cast
    linarith
  obtain ⟨τ, κ, l, hτ, hl, hκ, w114966⟩ := hK.w666279 _ E φ x
  obtain ⟨l₀, hl₀, w759487⟩ := hK.w445933 Φ.X ν ν' Φ.v222264 s r k cl hs E _ a b m ha hb
  choose Z w512847 hZ' w577773 using fun j => hM j E φ τ κ _ (h0.trans hle) hκ fun g hg γ hγ => by
    have hx : v586620 (x.1 ≫ φ.i) ∈ Φ.π ⁻¹ᵁ (P j).V := by
      rw [hw]
      change Φ.π _ ∈ (P j).V
      rw [hπ]
      exact hγ.1
    refine (hc (pull j g) (Or.inr (Set.mem_iUnion.2 ⟨j, g, hg, rfl⟩)) γ ?_).trans hle
    refine ((hK.w253152 _ E _).2.1 _ _ _ _ hx).2 ((((hK.w660601 _ _ E).1 _).2.2 _ _ _ _ g γ hx).2 ?_)
    rw [ht]
    exact hγ
  have hfw : w784698 (v586620 (x.1 ≫ φ.i)) (Φ.f (v586620 (x.1 ≫ φ.i))) := (hf _).2.2 (by rwa [hw])
  obtain ⟨ε, hε, hε'⟩ := w139333 (f := (Φ.f (v586620 (x.1 ≫ φ.i)))⁻¹) hK.w253152
    ⟨inv_ne_zero hfw.1, hfw.2.2, by rw [inv_inv]; exact hfw.2.1⟩
  have key : ∀ i : {i // v586620 (x.1 ≫ φ.i) ∈ W i}, ∃ η' A e, e ≠ 0 ∧ v230335 (x.1 ≫ φ.i) (Φ.f (y i)) e ∧
      v230335 φ.q (η i ^ (m₀ + 1) * Φ.f (y i) / Φ.c (v586620 φ.q) ^ m) η' ∧
      v230335 (x.1 ≫ φ.i) (η i ^ (m₀ + 1) / Φ.v222264 (v586620 (x.1 ≫ φ.i)) ^ m) A ∧
      w884518 x (φ.i ⁻¹' Set.range Φ.z) m τ (η' * κ ^ m) (A * e * ε ^ m * l ^ m) := fun ⟨i, hi⟩ => by
    have hr : ∀ z ∉ φ.i ⁻¹' Set.range Φ.z,
        η i ^ (m₀ + 1) * Φ.f (y i) / Φ.c (φ.i z) ^ m ∈ w461946 (φ.i z) := fun z hz => by
      have hu := (hf (φ.i z)).2.2 hz
      have w573381 : Φ.π (φ.i z) ∈ V i := by
        rw [hπ, ← hπ x.v903378, ← hw]
        exact (hη i).2.1 hi
      convert mul_mem (mul_mem (w307406 i _ w573381) hu.2.1) (pow_mem hu.2.2 m) using 1
      have := hu.1
      have := (hK.w859975 Φ.tow919280 (φ.i z)).1
      rw [w945100.v222264, div_pow, inv_pow]
      field_simp
    obtain ⟨η', w018422⟩ := w092835 (p := φ.q) (f := η i ^ (m₀ + 1) * Φ.f (y i) / Φ.c (v586620 φ.q) ^ m) (by
      rw [show v586620 φ.q = _ from (hK.w513425 _ _ φ.i).1]
      exact hr _ hgen)
    obtain ⟨A, w671926, hA⟩ := w139333 hK.w253152 (hunit i _ hi)
    obtain ⟨e, he0, he⟩ := w139333 hK.w253152 (v231634 ((hη i).2.2.2.1 _ hi).2 hfw)
    rw [div_mul_cancel₀ _ hfw.1] at he
    refine ⟨η', A, e, he0, he, w018422, hA, w114966 _ m _ _ _ hr w018422 ?_ (mul_ne_zero (mul_ne_zero w671926 he0) (pow_ne_zero _ hε))⟩
    convert w289981 (w289981 hA he) (w797314 hε' m) using 1
    have := hfw.1
    have := (hK.w859975 Φ.tow919280 (v586620 (x.1 ≫ φ.i))).1
    rw [w945100.v222264, div_pow, inv_pow]
    field_simp
  choose η' A e he0 he w018422 hA hY using key
  refine ⟨τ, l₀ * (ε ^ m * l ^ m) ^ k, Set.range fun i => (η' i * κ ^ m, A i * e i * ε ^ m * l ^ m),
    Finset.univ.biUnion Z, Finset.univ.image e, hτ,
    mul_ne_zero hl₀ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hε) (pow_ne_zero _ hl))), Set.finite_range _, ?_,
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => w512847 j), fun z hz => ?_, by simpa using he0, ?_,
    fun β hβ => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hY i
  · obtain ⟨j, -, hz⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨t1, t2, w823203, w748634⟩ := hZ' j z hz
    exact ⟨t1, t2, w823203.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)), w748634⟩
  · refine (Finset.sum_le_card_nsmul _ _ (c * (H + finrank ℚ E) : ℝ) fun w hw => ?_).trans ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      exact hc _ (Or.inl ⟨i, rfl⟩) _ (he i)
    · have : (Finset.univ.image e).card ≤ μ + 1 := Finset.card_image_le.trans
        ((Fintype.card_subtype_le _).trans (by simp))
      rw [nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      gcongr
  · obtain ⟨i, ⟨hi, hb⟩, hb'⟩ := hN E (x.1 ≫ φ.i) β hβ
    refine ⟨_, ⟨⟨i, hi⟩, rfl⟩, ⟨_, Finset.mem_image_of_mem e (Finset.mem_univ ⟨i, hi⟩), j (y i), fun i' => ?_⟩,
      fun β' hβ' w428092 => ?_⟩
    · obtain ⟨G, hG, hG'⟩ := hb _ ⟨i', rfl⟩
      have := w759487 _ _ _ _ i' (j (y i)) (by
        rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (hj _))
          (pow_ne_zero _ (div_ne_zero_iff.1 (hunit i _ hi).1).1))]) hG' (hA ⟨i, hi⟩)
      refine ⟨G, hβ.mono _ _ hG, ?_⟩
      have w911673 : A ⟨i, hi⟩ * e ⟨i, hi⟩ * ε ^ m * l ^ m / e ⟨i, hi⟩ = A ⟨i, hi⟩ * (ε ^ m * l ^ m) := by
        have := he0 ⟨i, hi⟩
        field_simp
      dsimp only
      rw [w911673, mul_pow (A _), mul_right_comm, this, mul_assoc]
    · obtain ⟨j', hj'⟩ := hb' _ _ φ.q β' hβ' w428092 hq
      obtain ⟨z, hz, hz'⟩ := w577773 j' β' _ _ hβ' hj' (w018422 ⟨i, hi⟩)
      refine ⟨z, Finset.mem_biUnion.2 ⟨j', Finset.mem_univ _, hz⟩, w289564 ?_ hz'⟩
      rw [← Finset.mul_prod_erase _ N' (Finset.mem_univ j'), ← mul_assoc]
      exact hβ'.mono _ _

end w439130.w285463.v296206
