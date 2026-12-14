module

public import P.M09024

@[expose] public section

noncomputable section

namespace w439130.V.w052580

open MvPolynomial w439130.V.w618655

private theorem w195268 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P)
    (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem w244170 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : w854558 g y x) (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, hb, h0⟩ := h
  exact ⟨H, hH, w195268 hb hg, h0⟩

private theorem w523119 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : w913216 g w x) (hg : g ≤ g') : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, h0, h1⟩ := h
  exact ⟨a, b, w195268 ha hg, w195268 hb hg, h0, h1⟩

private theorem w385598 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    w854558 1 y (y i) := by
  classical
  refine ⟨X (some i) - X none, sub_ne_zero.mpr fun h => Option.some_ne_none i (X_injective h),
    ⟨?_, ?_⟩, ?_⟩
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  · have hsub : (X (some i) - X none : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single (some i) 1, Finsupp.single none 1} := by
      refine (support_sub _ _ _).trans ?_
      rw [support_X, support_X]
      intro m hm
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    have hcoeff : ∀ m, ((X (some i) - X none : MvPolynomial (Option τ) ℤ).coeff m).natAbs ≤ 1 := by
      intro m
      rw [coeff_sub, coeff_X, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, _
        ≤ ∑ _m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, 1 :=
          Finset.sum_le_sum fun m _ => hcoeff m
      _ ≤ 2 ^ 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · simp

private theorem w592472 {τ K : Type} [Field K] [CharZero K] {e : ℕ} {y : τ → K}
    {x : K} (hy : AlgebraicIndependent ℚ y) (h : w854558 e y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  by_contra hx
  have hind : AlgebraicIndependent ℚ fun o : Option τ => o.elim x y :=
    (hy.option_iff_transcendental x).mpr hx
  have w512847 : AlgebraicIndependent ℤ fun o : Option τ => o.elim x y :=
    hind.restrictScalars (K := ℚ) (algebraMap ℤ ℚ).injective_int
  obtain ⟨H, hH, -, h0⟩ := h
  exact hH (w512847 (h0.trans (map_zero _).symm))

private theorem eval₂_mem {σ K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    (v : σ → K) (w573381 : ∀ i, v i ∈ L) (q : MvPolynomial σ ℤ) :
    eval₂Hom (Int.castRingHom K) v q ∈ L := by
  induction q using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, eval₂Hom_X']; exact mul_mem hp (w573381 i)

private theorem w107883 {R : Type} [CommRing R] (x : ℕ → R) (m : Bool × List ℕ) (p : v107705) :
    v107705.val x (m :: p) = (if m.1 then -1 else 1) * (m.2.map x).prod + v107705.val x p := by
  simp [v107705.val]

private theorem w887634 {R : Type} [CommRing R] (x : ℕ → R) (p q : v107705) :
    v107705.val x (p ++ q) = v107705.val x p + v107705.val x q := by
  simp [v107705.val]

private theorem w584438 {R α : Type} [CommRing R] (x : ℕ → R) (l : List α) (f : α → v107705) :
    v107705.val x (l.flatMap f) = (l.map fun a => v107705.val x (f a)).sum := by
  induction l with
  | nil => simp [v107705.val]
  | cons a l ih => rw [List.flatMap_cons, w887634, ih, List.map_cons, List.sum_cons]

private theorem w439090 {R : Type} [CommRing R] (x : ℕ → R) (N k : ℕ) (p : v107705)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, i < N) :
    v107705.val x (p.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate k N)) =
      v107705.val x p * x N ^ k := by
  induction p with
  | nil => simp [v107705.val]
  | cons m p ih =>
    rw [List.map_cons, w107883, w107883, ih fun m' hm' => hp m' (List.mem_cons_of_mem _ hm'),
      add_mul]
    have hf : m.2.filter (· < N) = m.2 :=
      List.filter_eq_self.2 fun i hi => by simpa using hp m (List.mem_cons_self ..) i hi
    simp only [hf, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    ring

private theorem w307802 {R : Type} [CommRing R] (x : ℕ → R) (N : ℕ) (w : List v107705)
    (hw : ∀ p ∈ w, ∀ m ∈ p, ∀ i ∈ m.2, i < N) :
    v107705.val x (v107705.v730958 N w) =
      x N ^ w.length + (w.zipIdx.map fun c => v107705.val x c.1 * x N ^ c.2).sum := by
  rw [v107705.v730958, w107883, w584438]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, List.map_replicate, List.prod_replicate]
  congr 2
  refine List.map_congr_left fun c hc => ?_
  exact w439090 x N c.2 c.1 (hw c.1 (List.fst_mem_of_mem_zipIdx hc))

private theorem w463101 {M : Type} [AddCommMonoid M] (r : ℕ → v107705) (F : v107705 → ℕ → M)
    (d : ℕ) : ((((List.range d).map r).zipIdx).map fun c => F c.1 c.2).sum =
      ∑ k ∈ Finset.range d, F (r k) k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp

private theorem w036669 {σ τ : Type} (f : σ → τ) (hf : Function.Injective f)
    (p : MvPolynomial σ ℤ) :
    ∑ m ∈ (rename f p).support, ((rename f p).coeff m).natAbs =
      ∑ m ∈ p.support, (p.coeff m).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  have w974735 : ∀ m c, c ≤ G^[m] c := by
    intro m
    induction m with
    | zero => intro c; rfl
    | succ m ih =>
      intro c
      rw [Function.iterate_succ_apply']
      exact (ih c).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 _) |>.trans' (by omega))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (w974735 k b)

theorem w198238 : w973855 := by
  intro dual w727006 h G G' hL hsize hS hmonic w262127 w480939 g K ι _ _ _ a n Y w hcard hY hw htop
  classical
  obtain ⟨hG, hGG'⟩ := hL
  let c : Empty → K := fun k => k.elim
  let e : Fin (a + n) ≃ Fin a ⊕ Fin n := finSumFinEquiv.symm
  let T : Fin (a + n) → K := Y ∘ e
  have hT : AlgebraicIndependent ℚ T := hY.comp e e.injective
  have hTY : Set.range T = Set.range Y := e.surjective.range_comp Y
  let w' : (Fin a ⊕ Fin n) ⊕ ι → K := Sum.elim Y w
  have hmem : ∀ z : K, z ∈ gen w' := fun z => by
    change z ∈ gen (Sum.elim Y w)
    rw [htop]
    exact IntermediateField.mem_top
  have w751463 : ∀ l, w854558 g Y (w' l) := by
    rintro (j | l)
    · exact w244170 (w385598 Y j) (by rcases j with j | j <;> (have := j.pos; omega))
    · exact hw l
  have halg : ∀ z : K, IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) z := by
    intro z
    have hz := hmem z
    rw [hTY]
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact w592472 hY (w751463 l)
    | algebraMap q =>
      exact isAlgebraic_algebraMap (R := Algebra.adjoin ℚ (Set.range Y))
        (⟨algebraMap ℚ K q, Subalgebra.algebraMap_mem _ q⟩ : Algebra.adjoin ℚ (Set.range Y))
    | add x y _ _ hx hy => exact hx.add hy
    | inv x _ hx => exact IsAlgebraic.inv_iff.mpr hx
    | mul x y _ _ hx hy => exact hx.mul hy
  have w306801 : IsTranscendenceBasis ℚ T := by
    rw [hT.isTranscendenceBasis_iff_isAlgebraic]
    exact ⟨halg⟩
  have hbot : gen c = ⊥ := by
    change IntermediateField.adjoin ℚ (Set.range c) = ⊥
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have : Algebra.IsIntegral ℚ (gen c) := by rw [hbot]; infer_instance
  have hbasis : IsTranscendenceBasis (gen c) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (gen c)).1 w306801
  obtain ⟨D, w363338, w637352⟩ := dual K (gen c) (a + n) T hbasis
  have hfg : (⊤ : IntermediateField (gen c) K).FG := by
    refine ⟨(Set.finite_range w').toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro z _
    have h1 : IntermediateField.adjoin ℚ (Set.range w') ≤
        (IntermediateField.adjoin (gen c) (Set.range w')).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin (gen c) (Set.range w'))
    exact h1 (hmem z)
  let w946805 : w439130.V.v386368 :=
    { K := K
      κ := gen c
      w775708 := ⟨(Set.finite_range c).toFinset, by rw [Set.Finite.coe_toFinset]⟩
      fg := hfg
      s := a + n
      T := T
      basis := hbasis
      D := D
      vertical := w363338
      dual := w637352 }
  have w692249 : Field.v686540 (3 * g + 1) w946805 Y c w' := by
    refine ⟨hY, rfl, ?_, ?_, fun k => k.elim, fun l => w244170 (w751463 l) (by omega),
      fun i => w244170 (w385598 Y (e i)) (by omega)⟩
    · change IntermediateField.adjoin ℚ (Set.range (Sum.elim c w')) = ⊤
      rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
      exact htop
    · change Fintype.card (Fin a ⊕ Fin n) + Fintype.card Empty +
        Fintype.card ((Fin a ⊕ Fin n) ⊕ ι) + (a + n) ≤ 3 * g + 1
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]
      omega
  obtain ⟨ϑ, W, w370961, w703229, w939007, w432456, -, -, hrep⟩ := hmonic (3 * g + 1) w946805 _ _ _ Y c w' w692249
  let x : ℕ → K := fun k => if hk : k < a + n then T ⟨k, hk⟩ else if k = a + n then ϑ else 0
  have w254762 : ∀ i : Fin (a + n), x i = T i := fun i => by simp [x, i.isLt]
  have w254376 : x (a + n) = ϑ := by simp [x]
  let φ : Empty ⊕ Fin (a + n) → ℕ := Sum.elim (fun k => k.elim) fun i => (i : ℕ)
  have hφ : Function.Injective φ := by
    rintro (k | i) (k' | i') hii
    · exact k.elim
    · exact k.elim
    · exact k'.elim
    · exact congrArg Sum.inr (Fin.ext hii)
  have hxφ : x ∘ φ = Sum.elim c T := by
    funext k
    rcases k with k | i
    · exact k.elim
    · exact w254762 i
  have w644139 := fun k => (w727006 [] []).2.2.2.2.2.2 (rename φ (W.coeff k))
  choose r hr using w644139
  let w127315 : List v107705 := (List.range W.natDegree).map r
  have w211270 : ∀ p ∈ w127315, ∀ m ∈ p, ∀ i ∈ m.2, i < a + n := by
    intro p hp m hm i hi
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
    have hsupp := (hr k).2.2 m hm
    have w573381 : i ∈ (rename φ (W.coeff k)).vars := by
      rw [mem_vars_iff_mem_support]
      exact ⟨_, hsupp, by rw [Multiset.toFinsupp_support]; simpa using hi⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename φ _ w573381)
    rcases v with v | v
    · exact v.elim
    · exact v.isLt
  have w107972 : ∀ k, v107705.val x (r k) = w021680 c T (W.coeff k) := by
    intro k
    rw [(w727006 (r k) []).2.2.2.2.2.1 K x, (hr k).1, aeval_rename, hxφ]
    rfl
  have hW : (v107705.v730958 (a + n) w127315).val x = 0 := by
    rw [w307802 x (a + n) w127315 w211270, w463101 r (fun p k => v107705.val x p * x (a + n) ^ k)]
    simp only [w127315, List.length_map, List.length_range, w107972, w254376]
    have h1 : w930919 c T ϑ W = 0 := w432456
    rw [w930919, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, w939007.coeff_natDegree,
      map_one, one_mul] at h1
    rw [← h1, add_comm]
  have hind : AlgebraicIndependent ℚ fun i : Fin (a + n) => x i := by
    have : (fun i : Fin (a + n) => x i) = T := funext w254762
    rw [this]
    exact hT
  let L : IntermediateField ℚ K := gen fun i : Fin (a + n + 1) => x i
  have w762939 : ∀ i, T i ∈ L := fun i => by
    have h1 := IntermediateField.subset_adjoin ℚ (Set.range fun i : Fin (a + n + 1) => x i)
      ⟨Fin.castSucc i, rfl⟩
    simpa [w254762] using h1
  have w775709 : ϑ ∈ L := by
    have h1 := IntermediateField.subset_adjoin ℚ (Set.range fun i : Fin (a + n + 1) => x i)
      ⟨Fin.last _, rfl⟩
    simpa [w254376] using h1
  have w410468 : ∀ k, Sum.elim c T k ∈ L := by
    rintro (k | i)
    · exact k.elim
    · exact w762939 i
  have w118161 : ∀ p : Polynomial (MvPolynomial (Empty ⊕ Fin (a + n)) ℤ), w930919 c T ϑ p ∈ L := by
    intro p
    rw [w930919, Polynomial.eval₂_eq_sum_range]
    exact sum_mem fun k _ => mul_mem (eval₂_mem L _ w410468 _) (pow_mem w775709 _)
  have hgen : (gen fun i : Fin (a + n + 1) => x i) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    refine IntermediateField.adjoin_le_iff.mpr ?_ (hmem z)
    rintro _ ⟨j | l, rfl⟩
    · change Y j ∈ L
      have := w762939 (e.symm j)
      simpa [T] using this
    · obtain ⟨q, p, -, -, w190203, w221290⟩ := hrep (3 * g + 1) le_rfl (w l)
        (w244170 (hw l) (by omega))
      have hwl : w l = w930919 c T ϑ p / w021680 c T q :=
        eq_div_of_mul_eq w190203 (by rw [mul_comm]; exact w221290)
      change w l ∈ L
      rw [hwl]
      exact div_mem (w118161 p) (eval₂_mem L _ w410468 q)
  have w000035 : W.natDegree ≤ G (3 * g + 1) := w703229.1
  have w298107 : Encodable.encode (a, n, w127315) ≤ G (g + G (3 * g + 1)) := by
    refine w262127 _ a n w127315 ?_ ?_
    · simp only [w127315, List.length_map, List.length_range]
      omega
    · intro p hp
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
      refine ⟨?_, fun m hm => ⟨?_, fun i hi => ?_⟩⟩
      · rw [(hr k).2.1, w036669 φ hφ]
        exact (w703229.2 k).2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      · have hsupp := (hr k).2.2 m hm
        have h1 := le_totalDegree hsupp
        have h2 := (totalDegree_rename_le φ (W.coeff k)).trans (w703229.2 k).1
        have h3 : (Multiset.toFinsupp (m.2 : Multiset ℕ)).sum (fun _ e => e) = m.2.length := by
          exact (Multiset.toFinsupp_sum_eq _).trans (by simp)
        omega
      · have := w211270 _ hp m hm i hi
        omega
  set i₀ := Encodable.encode (a, n, w127315) with hi₀
  have w124260 : Nat.find (h i₀) ≤ G i₀ := by
    refine le_trans ?_ (hsize i₀)
    exact Finset.single_le_sum (f := fun i => Nat.find (h i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_self i₀))
  have hspec : w030219 i₀ (Nat.find (h i₀)) = true := Nat.find_spec (h i₀)
  generalize Nat.find (h i₀) = cn at hspec w124260
  simp only [w030219, hi₀, Encodable.encodek, Option.all_some] at hspec
  obtain ⟨cl, w005232, w799918⟩ := (Option.any_eq_true _ _).1 hspec
  have w754823 : Encodable.encode cl = cn := Encodable.mem_decode₂.1 (Option.mem_def.2 w005232)
  have key := w480939 a n w127315 cl w799918 K x hind hW hgen
  have hxa : (fun i : Fin a => x i) = Y ∘ Sum.inl := by
    funext i
    have h1 : ((i : ℕ)) < a + n := by omega
    have h2 : (⟨i, h1⟩ : Fin (a + n)) = Fin.castAdd n i := rfl
    simp only [x, h1, dite_true, T, Function.comp_apply, e, h2, finSumFinEquiv_symm_apply_castAdd]
  rw [hxa] at key
  obtain ⟨J, w513829, A, hcomp, hA⟩ := key
  have w974735 : ∀ m b, b ≤ G^[m] b := fun m b => by
    simpa using w496146 hG (Nat.zero_le m) b
  have w987077 : ∀ b, 3 * b + 1 ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 3 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
    exact (h2.trans h1).trans (hG.2 b)
  set g₂ := g + G (3 * g + 1) with hg₂
  have w088414 : g₂ ≤ G^[3] g := by
    have h1 : G (3 * g + 1) ≤ G (G g) := hG.1 (w987077 g)
    have h2 : g ≤ G (G g) := w974735 2 g
    have h3 := w987077 (G (G g))
    change g + G (3 * g + 1) ≤ G (G (G g))
    omega
  set B := G (G (G g₂)) with hB
  have w351976 : ∀ z, z ≤ G B → z ≤ G' g := by
    intro z hz
    have h1 : G B ≤ G^[4] (G^[3] g) := (hG.1.iterate 4) w088414
    have h2 : G^[4] (G^[3] g) ≤ G^[99] g := by
      rw [← Function.iterate_add_apply]
      exact w496146 hG (by norm_num) g
    exact hz.trans (h1.trans (h2.trans (hGG' g)))
  have w536415 : G (Encodable.encode cl) ≤ B := by
    rw [w754823]
    exact hG.1 (w124260.trans (hG.1 w298107))
  have w489823 : ∀ z, z ≤ B → z ≤ G' g := fun z hz => w351976 z (hz.trans (w974735 1 B))
  have w797633 : G (3 * g + 1) ≤ B := by
    have h1 : G (3 * g + 1) ≤ g₂ := by omega
    exact h1.trans (w974735 3 g₂)
  let E : w198150 := ⟨K, Fin a ⊕ Fin n, Y, hY⟩
  have hxB : ∀ i : Fin (a + n + 1), w854558 B Y (x i) := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · rw [Fin.val_castSucc, w254762]
      exact w244170 (w385598 Y (e i)) (by have := w987077 (3 * g + 1); omega)
    · rw [Fin.val_last, w254376]
      exact w244170 w370961 w797633
  refine ⟨J, w513829.trans (w489823 _ w536415), A, hcomp, fun j => ⟨w489823 _ ((hA j).1.trans w536415),
    fun i => ?_, fun i => w195268 ((hA j).2.2.1 i) (w489823 _ w536415),
    w195268 (hA j).2.2.2 (w489823 _ w536415)⟩⟩
  have hq : w913216 B (fun i : Fin (a + n + 1) => x i) ((A j).x i) :=
    w523119 ((hA j).2.1 i) w536415
  exact w244170 ((hS.2.1 E B (Fin (a + n + 1))).1 (fun i => x i) _ hxB hq) (w351976 _ le_rfl)

end w439130.V.w052580
