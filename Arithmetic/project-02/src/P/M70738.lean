import P.M25736

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace w210960

theorem w072068 {K : Type} [Field K] (A : ValuationSubring K) {x y : K} (hx : x ∈ A)
    (hy : y ∈ A.nonunits) : x * y ∈ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hy ⊢
  rw [map_mul]
  have hx' := (A.valuation_le_one_iff x).2 hx
  calc A.valuation x * A.valuation y ≤ 1 * A.valuation y := by gcongr
    _ < 1 := by rwa [one_mul]

theorem w432597 {K L : Type} [Field K] [Field L] (f : K →+* L) (V : ValuationSubring L)
    (x : K) : x ∈ (V.comap f).nonunits ↔ f x ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem w810151 {K : Type} [Field K] (A : ValuationSubring K) {x : K}
    (hx : x ∉ A.nonunits) : x ≠ 0 ∧ x⁻¹ ∈ A := by
  rw [ValuationSubring.mem_nonunits_iff_or] at hx
  push Not at hx
  exact hx

theorem w230297 {F K : Type} [Field F] [Field K] [Algebra F w687479] [Algebra w687479 K] [Algebra F K]
    [IsScalarTower F w687479 K] (O : ValuationSubring F) (V : ValuationSubring K)
    (hV : ∀ a : O, algebraMap F K a ∈ V) (b : K) (hb : b ∈ V) (p : Polynomial O) (hp : p.Monic)
    (hpb : p.eval₂ ((algebraMap F K).comp O.subtype) b ∈ V.nonunits) :
    ∃ a : w687479, b - algebraMap w687479 K a ∈ V.nonunits := by
  set q := p.map ((algebraMap F w687479).comp O.subtype) with hq
  have hqm : q.Monic := hp.map _
  have hcomp : (algebraMap w687479 K).comp ((algebraMap F w687479).comp O.subtype) =
      (algebraMap F K).comp O.subtype := by
    ext a; simp [IsScalarTower.algebraMap_apply F w687479 K]
  have hsplit : q = (q.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    (IsAlgClosed.splits q).eq_prod_roots_of_monic hqm
  have heval : p.eval₂ ((algebraMap F K).comp O.subtype) b =
      (q.roots.map fun r => b - algebraMap w687479 K r).prod := by
    rw [← hcomp, ← Polynomial.eval₂_map, ← hq]
    conv_lhs => rw [hsplit]
    rw [Polynomial.eval₂_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro r _
    simp
  have w432456 : ∀ r ∈ q.roots, algebraMap w687479 K r ∈ V := by
    intro r hr
    have hr0 : q.eval r = 0 := (Polynomial.mem_roots hqm.ne_zero).1 hr
    let φ : O →+* V := ((algebraMap F K).comp O.subtype).codRestrict V.toSubring hV
    have hint : IsIntegral V (algebraMap w687479 K r) := by
      refine ⟨p.map φ, hp.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      have : (algebraMap V K).comp φ = (algebraMap F K).comp O.subtype := by
        ext a; rfl
      rw [this, ← hcomp, ← Polynomial.eval₂_map, ← hq]
      have h2 := Polynomial.hom_eval₂ q (RingHom.id w687479) (algebraMap w687479 K) r
      rw [RingHom.comp_id] at h2
      rw [← h2]
      change algebraMap w687479 K (q.eval r) = 0
      simp [hr0]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hy]; exact y.2
  by_contra w713276
  push Not at w713276
  have w313712 : V.valuation (q.roots.map fun r => b - algebraMap w687479 K r).prod = 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hmem : b - algebraMap w687479 K r ∈ V := V.sub_mem hb (w432456 r hr)
    have hle := (V.valuation_le_one_iff _).2 hmem
    have hnl : ¬ V.valuation (b - algebraMap w687479 K r) < 1 := by
      rw [← ValuationSubring.mem_nonunits_iff]; exact w713276 r
    exact le_antisymm hle (not_lt.1 hnl)
  rw [heval, ValuationSubring.mem_nonunits_iff, w313712] at hpb
  exact lt_irrefl _ hpb


section basis

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (d : Derivation F K K) {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K)

theorem w708764 {w N : ℕ} {G : Fin N → K} (hG : v359387 O d B θ w G) (c : Fin N → O) (i : Fin n) :
    (∑ j, ((c j : O) : F) • G j) / θ i ^ w ∈ B i :=
  (hG.2.2 (fun j => (c j : F))).1 (fun j => (c j).2) i

theorem w410123 {w N : ℕ} {G : Fin N → K} (hG : v359387 O d B θ w G) (j : Fin N)
    (i : Fin n) : G j / θ i ^ w ∈ B i := by
  have h := w708764 O d B θ hG (Pi.single j 1) i
  have hs : ∑ k, (((Pi.single j 1 : Fin N → O) k : O) : F) • G k = G j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  rwa [hs] at h

theorem v201049 {N : ℕ} (G : Fin N → K) (γ : Matrix (Fin N) (Fin N) F) (c : Fin N → F) :
    ∑ j, c j • ∑ k, γ j k • G k = ∑ k, (Matrix.vecMul c γ) k • G k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
  exact Finset.sum_comm

theorem w480300 {N : ℕ} (γ : Matrix (Fin N) (Fin N) O) (c : Fin N → F)
    (hc : ∀ j, c j ∈ O) (k : Fin N) : Matrix.vecMul c (γ.map (↑)) k ∈ O := by
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
  exact O.sum_mem fun j _ => O.mul_mem _ _ (hc j) (γ j k).2

theorem w180997 {w N : ℕ} {G : Fin N → K} (hG : v359387 O d B θ w G)
    (γ : Matrix (Fin N) (Fin N) O) (hγ : IsUnit γ.det) :
    v359387 O d B θ w (fun j => ∑ k, ((γ j k : O) : F) • G k) := by
  set w561207 : Matrix (Fin N) (Fin N) F := γ.map (↑) with w087268
  set w390726 : Matrix (Fin N) (Fin N) F := γ⁻¹.map (↑) with w789391
  have w428092 : ∀ M M' : Matrix (Fin N) (Fin N) O,
      (M * M').map (fun x : O => (x : F)) = M.map (↑) * M'.map (↑) := fun M M' =>
    Matrix.map_mul (f := O.subtype)
  have h1 : w561207 * w390726 = 1 := by
    rw [w087268, w789391, ← w428092, Matrix.mul_nonsing_inv _ hγ]; simp
  have h2 : w390726 * w561207 = 1 := by
    rw [w087268, w789391, ← w428092, Matrix.nonsing_inv_mul _ hγ]; simp
  have hsum : ∀ c : Fin N → F, ∑ j, c j • (fun j => ∑ k, ((γ j k : O) : F) • G k) j =
      ∑ k, (Matrix.vecMul c w561207) k • G k := fun c => v201049 G w561207 c
  have w266882 : ∀ c : Fin N → F, Matrix.vecMul (Matrix.vecMul c w561207) w390726 = c := by
    intro c; rw [Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
  have w717866 : ∀ c : Fin N → F, Matrix.vecMul (Matrix.vecMul c w390726) w561207 = c := by
    intro c; rw [Matrix.vecMul_vecMul, h2, Matrix.vecMul_one]
  have w477261 : ∀ φ, φ ∈ Submodule.span F (Set.range G) ↔
      φ ∈ Submodule.span F (Set.range fun j => ∑ k, ((γ j k : O) : F) • G k) := by
    intro φ
    rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨Matrix.vecMul b w390726, by rw [hsum, w717866]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨Matrix.vecMul c w561207, (hsum c).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [hsum] at hc
    have h0 := Fintype.linearIndependent_iff.1 hG.1 _ hc
    have : Matrix.vecMul c w561207 = 0 := funext h0
    intro j
    rw [← w266882 c, this, Matrix.zero_vecMul]; rfl
  · intro φ
    rw [hG.2.1 φ, w477261]
  · intro a
    rw [hsum, ← hG.2.2]
    constructor
    · intro ha k; exact w480300 O γ a ha k
    · intro ha j
      rw [← w266882 a]
      exact w480300 O γ⁻¹ _ ha j

end basis


section lam

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (d : Derivation F K K) {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K)
  (ch : ValuationSubring K → Fin n)

def lam {N : ℕ} (G : Fin N → K) (w : ℕ) : Submodule O (Fin N → O) where
  carrier := {c | w929671 O d B θ ch (fun i => (∑ k, ((c k : O) : F) • G k) / θ i ^ w)}
  add_mem' := by
    intro c c' hc hc' W hW hs
    have h1 := hc W hW hs
    have h2 := hc' W hW hs
    simp only [Pi.add_apply]
    push_cast
    simp only [add_smul, Finset.sum_add_distrib, add_div]
    exact W.nonunits.add_mem h1 h2
  zero_mem' := by
    intro W _ _
    simp
  smul_mem' := by
    intro c x hx W hW hs
    have h1 := hx W hW hs
    have heq : (∑ k, (((c • x) k : O) : F) • G k) / θ (ch W) ^ w =
        algebraMap F K c * ((∑ k, ((x k : O) : F) • G k) / θ (ch W) ^ w) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      simp only [mul_smul, ← Finset.smul_sum]
      rw [Algebra.smul_def, mul_div_assoc]
    simp only at h1 ⊢
    rw [heq]
    exact w072068 W ((hW c).2 c.2) h1

theorem w950264 (w057948 : v976633) {ν N w : ℕ} (hA : w731189 O d B θ ch ν)
    {G : Fin N → K} (hG : v359387 O d B θ w G) :
    ∃ G' : Fin N → K, v359387 O d B θ w G' ∧
      ∀ j : Fin N, ν ≤ j → w929671 O d B θ ch (fun i => G' j / θ i ^ w) := by
  obtain ⟨γ, hγ, w908846⟩ := w057948 O N ν (lam O d B θ ch G w) (by
    intro h
    obtain ⟨a, hu, w573381⟩ := hA.count (fun k i => (∑ j, ((h k j : O) : F) • G j) / θ i ^ w)
      (fun k i => w708764 O d B θ hG (h k) i)
    refine ⟨a, hu, ?_⟩
    change w929671 O d B θ ch (fun i => (∑ j, (((∑ k, a k • h k) j : O) : F) • G j) / θ i ^ w)
    have heq : (fun i => (∑ j, (((∑ k, a k • h k) j : O) : F) • G j) / θ i ^ w) =
        ∑ k, a k • (fun i => (∑ j, ((h k j : O) : F) • G j) / θ i ^ w) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      simp only [Algebra.smul_def, map_sum, map_mul, Finset.sum_mul, Finset.sum_div,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show algebraMap O K (a x) = algebraMap F K (a x) from rfl]
      ring
    rw [heq]; exact w573381)
  exact ⟨_, w180997 O d B θ hG γ hγ, fun j hj => w908846 j hj⟩

end lam

theorem w899678 {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F w687479] [Algebra K₀ K]
    [Algebra w687479 K] [Algebra F K₀] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F w687479 K]
    {N : ℕ} (G : Fin N → K₀) :
    Submodule.span w687479 (algebraMap K₀ K '' (Submodule.span F (Set.range G) : Set K₀)) =
      Submodule.span w687479 (Set.range (algebraMap K₀ K ∘ G)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hx
    rw [map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have : algebraMap K₀ K (c j • G j) = algebraMap F w687479 (c j) • algebraMap K₀ K (G j) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨G j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩

end w210960
theorem w210960 : w198882 := by
  intro w840653 w493687 w057948 w496660 w544230 w284257 F K₀ _ _ _ _ w653367 K _ _ _ _ _ _ _ _ X d hadj hx hD n' C l O n ν
    B θ ch hg hO w890316 hA
  have w419318 : O ≠ ⊤ := by
    obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot l.maximalIdeal.ne_bot
    have hlt : l (algebraMap (𝓞 F) F x) < 1 := by
      rw [← NumberField.FinitePlace.norm_embedding_eq]
      exact (NumberField.FinitePlace.norm_lt_one_iff_mem F l.maximalIdeal x).2 hxm
    have hy0 : algebraMap (𝓞 F) F x ≠ 0 := fun h =>
      hx0 (IsFractionRing.injective (𝓞 F) F (by rw [h, map_zero]))
    have hpos : 0 < l (algebraMap (𝓞 F) F x) := NumberField.FinitePlace.pos_iff.2 hy0
    intro htop
    have hmem : (algebraMap (𝓞 F) F x)⁻¹ ∈ O := htop ▸ ValuationSubring.mem_top _
    have hle := (hO _).1 hmem
    rw [map_inv₀] at hle
    have := (one_lt_inv₀ hpos).2 hlt
    linarith
  have hd : d ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hx
    have h1 := hD t
    rw [ht, X.hD] at h1
    simp at h1
  have hB : ∀ w, ∃ G : Fin (dim (w902588.w236986 w687479 K) w) → K₀,
      (2 ≤ w → v359387 O d B θ w G) ∧
      (2 ≤ w → ∀ j : Fin (dim (w902588.w236986 w687479 K) w), ν ≤ j →
        w929671 O d B θ ch (fun i => G j / θ i ^ w)) := by
    intro w
    by_cases hw : 2 ≤ w
    · obtain ⟨e, he, w477261⟩ := (w544230 F K₀ w653367 K X d hadj hx hD w).2.2 hw hg
      obtain ⟨G, hG⟩ := w493687 F K₀ w653367 O d w419318 hd n ν B θ ch hA w _ e he w477261
      obtain ⟨G', hG', w307406⟩ := w210960.w950264 O d B θ ch w057948 hA hG
      exact ⟨G', fun _ => hG', fun _ => w307406⟩
    · exact ⟨0, fun h => absurd h hw, fun h => absurd h hw⟩
  choose w929335 w075897 using hB
  choose w268332 w236722 using fun i => w496660 F K₀ w653367 O d w419318 hd (B i) (θ i) (hA.patch i)
  refine ⟨fun w j => algebraMap K₀ K (w929335 w j),
    (Finset.univ.biUnion w268332).image
      (fun W : ValuationSubring K₀ => (algebraMap K₀ K '' (W : Set K₀))),
    ?_, ?_⟩
  · intro w hw
    refine ⟨?_, fun j => (w890316 _).2 ⟨_, rfl⟩⟩
    rw [(w544230 F K₀ w653367 K X d hadj hx hD w).1]
    have w181343 : {φ | w799124 d w φ} = (Submodule.span F (Set.range (w929335 w)) : Set K₀) := by
      ext φ; exact ((w075897 w).1 hw).2.1 φ
    rw [w181343, w210960.w899678]; rfl
  intro v w573381
  have w772319 : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (w573381 a).trans (hO a).symm
  refine ⟨fun w hw a U w350689 w158765 => w284257 F K₀ w653367 K X d hadj hx hD O n B θ w419318 hA.patch w _ (w929335 w)
    ((w075897 w).1 hw) v w772319 a U w350689 w158765, ?_⟩
  intro V hV
  set W := V.comap (algebraMap K₀ K) with w591657
  have w413239 : ∀ f, f ∈ W ↔ algebraMap K₀ K f ∈ V := fun f => ValuationSubring.mem_comap
  have w737560 : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := by
    intro a; rw [IsScalarTower.algebraMap_apply F w687479 K, hV]; exact w772319 a
  have w214008 : w652623 O W := by
    intro a; rw [w413239, ← IsScalarTower.algebraMap_apply]; exact w737560 a
  set i := ch W with hi
  have w739831 : (B i : Set K₀) ⊆ W := hA.cover W w214008
  have P := hA.patch i
  obtain ⟨c, w673740, u, hθ⟩ := P.log W w739831
  have w636478 : algebraMap K₀ K (θ i) =
      algebraMap K₀ K c * (X.D (algebraMap K₀ K u) / algebraMap K₀ K u) := by
    rw [hθ, map_mul, map_div₀, hD]
  have w592488 : algebraMap K₀ K (θ i) ≠ 0 := (map_ne_zero _).2 P.ne
  have w148780 : ∀ w, 2 ≤ w → ∀ j, w929335 w j / θ i ^ w ∈ B i := fun w hw j =>
    w210960.w410123 O d B θ ((w075897 w).1 hw) j i
  have w428092 : ∀ w j, algebraMap K₀ K (w929335 w j) / algebraMap K₀ K (θ i) ^ w =
      algebraMap K₀ K (w929335 w j / θ i ^ w) := by
    intro w j; rw [map_div₀, map_pow]
  refine ⟨algebraMap K₀ K (θ i), w592488,
    ⟨algebraMap K₀ K c, (w413239 c).1 w673740, algebraMap K₀ K u, by rw [pow_one]; exact w636478⟩, ?_, ?_⟩
  · intro w hw j
    rw [w428092]; exact (w413239 _).1 (w739831 (w148780 w hw j))
  intro hT
  have w970608 : W ∉ w268332 i := by
    intro w603770
    apply hT
    have w181343 : {φ ∈ V | C.v542217 F φ} = algebraMap K₀ K '' (W : Set K₀) := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, w890316]
      constructor
      · rintro ⟨hφ, f, rfl⟩; exact ⟨f, (w413239 f).2 hφ, rfl⟩
      · rintro ⟨f, hf, rfl⟩; exact ⟨(w413239 f).1 hf, f, rfl⟩
    rw [w181343]
    exact Finset.mem_image.2 ⟨W, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, w603770⟩, rfl⟩
  have w005232 := w236722 i W w970608 w214008 w739831
  have w752278 : ∀ b ∈ B i, ∃ a : w687479, algebraMap K₀ K b - algebraMap w687479 K a ∈ V.nonunits := by
    intro b hb
    obtain ⟨p, w527694, hpb⟩ := w005232 b hb
    refine w210960.w230297 O V (fun a => (w737560 a).2 a.2) _ ((w413239 b).1 (w739831 hb)) p w527694 ?_
    rw [w591657, w210960.w432597] at hpb
    have heq : Polynomial.eval₂ ((algebraMap F K).comp O.subtype) (algebraMap K₀ K b) p =
        algebraMap K₀ K (Polynomial.aeval b p) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      ext a
      simp [IsScalarTower.algebraMap_apply F K₀ K]
      rfl
    rw [heq]; exact hpb
  refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
  · obtain ⟨a, ha⟩ := w752278 _ (w148780 w hw j)
    exact ⟨a, by rw [w428092]; exact ha⟩
  have w293279 : algebraMap K₀ K (w929335 2 j) =
      algebraMap K₀ K (w929335 2 j / θ i ^ 2) * algebraMap K₀ K (θ i) ^ 2 := by
    rw [← w428092, div_mul_cancel₀ _ (pow_ne_zero _ w592488)]
  have hq : algebraMap K₀ K (w929335 2 j / θ i ^ 2) ∈ V := (w413239 _).1 (w739831 (w148780 2 le_rfl j))
  by_cases w523213 : ∀ b ∈ B i, d b / θ i ∈ W.nonunits
  ·
    have w307406 : w929335 2 j / θ i ^ 2 ∈ W.nonunits := (w075897 2).2 le_rfl j hj W w214008 w523213
    rw [w591657, w210960.w432597] at w307406
    have h2 := w210960.w072068 V (V.pow_mem ((w413239 c).1 w673740) 2) w307406
    refine ⟨algebraMap K₀ K (w929335 2 j / θ i ^ 2) * algebraMap K₀ K c ^ 2, ?_, algebraMap K₀ K u, ?_⟩
    · rw [mul_comm]; exact h2
    · beta_reduce; rw [w293279, w636478]; ring
  ·
    push Not at w523213
    obtain ⟨b, hb, w872332⟩ := w523213
    obtain ⟨a, ha⟩ := w752278 b hb
    set u' := algebraMap K₀ K b - algebraMap w687479 K a with hu'
    have w575570 : X.D u' = algebraMap K₀ K (d b) := by
      rw [hu', map_sub, hD, Derivation.map_algebraMap, sub_zero]
    rw [w591657, w210960.w432597] at w872332
    obtain ⟨hs0, w585401⟩ := w210960.w810151 V w872332
    have hs : algebraMap K₀ K (d b / θ i) = X.D u' / algebraMap K₀ K (θ i) := by
      rw [map_div₀, w575570]
    have w327823 : X.D u' ≠ 0 := by intro h0; apply hs0; rw [hs, h0, zero_div]
    have hu0 : u' ≠ 0 := by intro h0; apply w327823; rw [h0, map_zero]
    have hc' : u' * (algebraMap K₀ K (d b / θ i))⁻¹ ∈ V.nonunits := by
      rw [mul_comm]; exact w210960.w072068 V w585401 ha
    have w425588 : algebraMap K₀ K (θ i) =
        u' * (algebraMap K₀ K (d b / θ i))⁻¹ * (X.D u' / u') := by
      rw [hs]; field_simp
    have h1 := w210960.w072068 V hq hc'
    have h2 := w210960.w072068 V (ValuationSubring.nonunits_subset hc') h1
    refine ⟨algebraMap K₀ K (w929335 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2, ?_,
      u', ?_⟩
    · have e : algebraMap K₀ K (w929335 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2 =
          u' * (algebraMap K₀ K (d b / θ i))⁻¹ *
            (algebraMap K₀ K (w929335 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹)) := by
        ring
      rw [e]; exact h2
    · beta_reduce; rw [w293279, w425588]; ring

end w439130.w893729.Scheme
