module
public import P.M30898
public import P.M73874
public import P.M46079
public import P.M88600
public import P.M75123
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Ideal.Colon

@[expose] public section

noncomputable section

namespace w439130.v875870.w604267
open AlgebraicGeometry NumberField Finset w439130.V.w052580 w667230

namespace w123210

section Norms
variable (hL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F)
include hL

theorem w616715 {N M : ℕ+} (h : N ∣ M) : w.bound N ≤ w.bound M := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := (hL F).2.1 w N c
  obtain ⟨h3, -⟩ := (hL F).2.1 w c c
  rw [h2]
  exact le_mul_of_one_le_right (zero_le_one.trans h1) h3

theorem w303786 (N : ℕ+) (n : ℕ) : w.bound 2 ^ n * w.bound N = w.bound (2 ^ n * N) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, ← ((hL F).2.1 w 2 _).2.1, pow_succ', mul_assoc]

theorem v830628 {ι : Type} (S : Finset ι) (x : ι → F) {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ i ∈ S, w.norm (x i) ≤ M) : w.norm (∑ i ∈ S, x i) ≤ w.bound 2 ^ S.card * M := by
  classical
  have hb := ((hL F).2.1 w 2 2).1
  induction S using Finset.induction_on with
  | empty => simpa using ((hL F).1 w 0 0).2.2.2.1.2 rfl ▸ hM
  | insert a S ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    calc w.norm (x a + ∑ i ∈ S, x i)
        ≤ w.bound 2 * max (w.norm (x a)) (w.norm (∑ i ∈ S, x i)) := ((hL F).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * (w.bound 2 ^ S.card * M) :=
          mul_le_mul_of_nonneg_left (max_le ((hx a (mem_insert_self a S)).trans
            (le_mul_of_one_le_left hM (one_le_pow₀ hb)))
            (ih fun i hi => hx i (mem_insert_of_mem hi))) (zero_le_one.trans hb)
      _ = w.bound 2 ^ (S.card + 1) * M := by ring

end Norms

theorem w704614 {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 1 ≤ B) (hab : a ≤ B * b)
    (hba : b ≤ B * a) : |-Real.log a + Real.log b| ≤ Real.log B := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 0 := le_antisymm (by simpa using hba) hb
    simp [this, Real.log_nonneg hB]
  have hb' : 0 < b := by
    by_contra h
    have : b = 0 := le_antisymm (not_lt.1 h) hb
    rw [this, mul_zero] at hab
    exact absurd hab (not_le.2 ha')
  rw [abs_le]
  constructor
  · have := Real.log_le_log ha' hab
    rw [Real.log_mul hB0.ne' hb'.ne'] at this
    linarith
  · have := Real.log_le_log hb' hba
    rw [Real.log_mul hB0.ne' ha'.ne'] at this
    linarith

section w874488
variable {k : Type} [Field k] {V : w667230 k}

theorem w112336 {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : w462873 U t)
    (j : Fin s) {x : V.X} (hx : x ∈ U.1) : w078076 x (t j) :=
  (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

theorem w135050 {Y : V.X.IdealSheafData} {x : V.X} {f : V.K}
    (hf : f ∈ w943580 Y x) : w078076 x f := by
  obtain ⟨U, hx, a, -, rfl⟩ := hf
  exact ⟨_, rfl⟩

theorem w465244 {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {n : ℕ}
    {h : Fin n → V.K} (hh : w085055 Y U h) {x : V.X} (hx : x ∈ U.1) (l : Fin n) :
    h l ∈ w943580 Y x := by
  classical
  refine (hh x hx (h l)).2 ⟨Pi.single l 1, fun i => ?_, by simp [Pi.single_apply]⟩
  by_cases hi : i = l
  · rw [hi, Pi.single_eq_same]
    exact (w461946 x).one_mem
  · rw [Pi.single_eq_of_ne hi]
    exact (w461946 x).zero_mem

theorem w636695 (hC : w825710) (hU : w207360) {U U' : V.X.affineOpens}
    {s s' : ℕ} {t : Fin s → V.K} {t' : Fin s' → V.K} (ht : w462873 U t)
    (ht' : w462873 U' t') (w713276 : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (O : ValuationSubring V.K)
    (hO : (Algebra.adjoin k (Set.range (Sum.elim t t'))).toSubring ≤ O.toSubring) :
    ∃ x ∈ U.1, x ∈ U'.1 ∧ ∀ g, w078076 x g → g ∈ O := by
  have hsub : ∀ {r : ℕ} (u : Fin r → V.K), Set.range u ⊆ Set.range (Sum.elim t t') →
      ∀ f ∈ Algebra.adjoin k (Set.range u), f ∈ O :=
    fun u hu f hf => hO (Algebra.adjoin_mono hu hf)
  obtain ⟨x, hx, hdx⟩ := hC k V U O w713276 fun f hf =>
    hsub t (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inl j, rfl⟩) f ((ht f).1 hf)
  obtain ⟨y, hy, hdy⟩ := hC k V U' O hne' fun f hf =>
    hsub t' (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inr j, rfl⟩) f ((ht' f).1 hf)
  obtain rfl := hU k V O x y hdx hdy
  exact ⟨x, hx, hy, fun g ⟨a, ha⟩ => ha ▸ hdx.1 a⟩

theorem w675812 {x : V.X} {ι : Type} (S : Finset ι) (b : ι → V.K)
    (hb : ∀ i ∈ S, w784698 x (b i)) : w784698 x (∏ i ∈ S, b i) := by
  refine Finset.prod_induction b (w784698 x) (fun _ _ h h' => h.mul h') ?_ hb
  have h1 : w078076 x 1 := (w461946 x).one_mem
  exact ⟨one_ne_zero, h1, by simpa using h1⟩

theorem w236424 (hC : w825710) (hU : w207360) (hS : w138085)
    {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {s s' n n' : ℕ} {t : Fin s → V.K}
    {t' : Fin s' → V.K} {h : Fin n → V.K} {h' : Fin n' → V.K} (ht : w462873 U t)
    (ht' : w462873 U' t') (w713276 : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (hh : w085055 Y U h) (hh' : w085055 Y U' h') (j : Fin n') :
    ∃ a : Fin n → V.K, (∀ l, a l ∈ Algebra.adjoin k (Set.range (Sum.elim t t'))) ∧
      h' j = ∑ l, a l * h l := by
  classical
  let R : Subring V.K := (Algebra.adjoin k (Set.range (Sum.elim t t'))).toSubring
  let N : Submodule R V.K := Submodule.span R (Set.range h)
  suffices hmem : h' j ∈ N by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hmem
    exact ⟨fun l => c l, fun l => (c l).2, by rw [← hc]; rfl⟩
  by_contra hnot
  have htop : N.colon {h' j} ≠ ⊤ := fun htop =>
    hnot (by simpa using Submodule.mem_colon_singleton.1 (htop ▸ Submodule.mem_top : (1 : R) ∈ _))
  obtain ⟨B, w544230, hCB⟩ := Ideal.image_subset_nonunits_valuationSubring _ htop
  obtain ⟨x, hx, hx', hxB⟩ := w636695 hC hU ht ht' w713276 hne' B w544230
  obtain ⟨c, hc, hfc⟩ := (hh x hx (h' j)).1 (w465244 hh' hx' j)
  choose a b hab hb hba using fun l => hS k V U x (c l) hx (hc l)
  have hR : ∀ f, (∀ y ∈ U.1, w078076 y f) → f ∈ R := fun f hf =>
    Algebra.adjoin_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) ((ht f).1 hf)
  have hβ : w784698 x (∏ l, b l) := w675812 _ _ fun l _ => hb l
  have w668084 : (∏ l, b l) ∈ R := R.prod_mem fun l _ => hR _ fun y hy => (hab l y hy).2
  have w670316 : (⟨_, w668084⟩ : R) ∈ N.colon {h' j} := by
    refine Submodule.mem_colon_singleton.2 ?_
    have : (∏ l, b l) * h' j = ∑ l, ((∏ m ∈ univ.erase l, b m) * a l) * h l := by
      rw [hfc, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [← hba l, ← prod_erase_mul _ _ (mem_univ l)]
      ring
    change (∏ l, b l) * h' j ∈ N
    rw [this]
    refine N.sum_mem fun l _ => ?_
    have w639332 : (∏ m ∈ univ.erase l, b m) * a l ∈ R :=
      R.mul_mem (R.prod_mem fun m _ => hR _ fun y hy => (hab m y hy).2) (hR _ fun y hy => (hab l y hy).1)
    exact N.smul_mem (⟨_, w639332⟩ : R) (Submodule.subset_span ⟨l, rfl⟩)
  have hnon := hCB ⟨_, w670316, rfl⟩
  rcases (ValuationSubring.mem_nonunits_iff_or B).1 hnon with h0 | hinv
  · exact hβ.1 h0
  · exact hinv (hxB _ hβ.2.2)

end w874488

section Values
variable {k : Type} [Field k] {V : w667230 k} {F : Type} [Field F] [Algebra k F]

theorem w963184 (P : V.v294081 F) {ι : Type} (S : Finset ι) {u : ι → V.K}
    (hu : ∀ i, w078076 P.pt (u i)) : P.v080867 (∑ i ∈ S, u i) = ∑ i ∈ S, P.v080867 (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← map_zero (algebraMap k V.K), v294081.v728586, map_zero]
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha,
      P.w127389 (hu a) ((w461946 P.pt).sum_mem fun i _ => hu i), ih]

end Values

theorem w407167 (hL : w110534) (w982678 : w558349) (hC : w825710)
    (hU : w207360) (hS : w138085) {k : Type} [Field k] [NumberField k] {V : w667230 k}
    {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {s s' n n' : ℕ} {t : Fin s → V.K}
    {t' : Fin s' → V.K} {h : Fin n → V.K} {h' : Fin n' → V.K} (ht : w462873 U t)
    (ht' : w462873 U' t') (w713276 : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (hh : w085055 Y U h) (hh' : w085055 Y U' h') (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (w : w877358 F),
      P.pt ∈ U.1 → P.pt ∈ U'.1 → (∀ j, w.norm (P.v080867 (t j)) ≤ w.bound N) →
        (∀ j, w.norm (P.v080867 (t' j)) ≤ w.bound N) →
          (⨆ j, w.norm (P.v080867 (h' j))) ≤ w.bound M * ⨆ l, w.norm (P.v080867 (h l)) := by
  choose a ha hsum using w236424 hC hU hS ht ht' w713276 hne' hh hh'
  choose w027302 w984532 using fun j l => w982678 k V _ (Sum.elim t t') (a j l) (ha j l) N
  refine ⟨2 ^ n * ∏ j, ∏ l, w027302 j l, fun F _ _ _ P w hP hP' hb hb' => ?_⟩
  have w451795 := (hL F).1 w
  have hreg : ∀ i, w078076 P.pt (Sum.elim t t' i) := by
    rintro (i | i)
    · exact w112336 ht i hP
    · exact w112336 ht' i hP'
  have w700477 : ∀ i, w.norm (P.v080867 (Sum.elim t t' i)) ≤ w.bound N := by
    rintro (i | i)
    · exact hb i
    · exact hb' i
  have w365142 : ∀ l, w078076 P.pt (h l) := fun l =>
    w135050 (w465244 hh hP l)
  set S := ⨆ l, w.norm (P.v080867 (h l))
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun l => (w451795 _ 0).2.2.1
  have hle : ∀ l, w.norm (P.v080867 (h l)) ≤ S := fun l =>
    le_ciSup (Set.finite_range fun l => w.norm (P.v080867 (h l))).bddAbove l
  have hM1 := ((hL F).2.1 w (∏ j, ∏ l, w027302 j l) 1).1
  refine Real.iSup_le (fun j => ?_) (mul_nonneg (zero_le_one.trans ((hL F).2.1 w _ 1).1) hS0)
  rw [hsum j, w963184 P _ fun l => (w461946 P.pt).mul_mem (w984532 j l F P w hreg w700477).1 (w365142 l),
    ← w303786 hL, mul_assoc]
  have := v830628 hL w univ (fun l => P.v080867 (a j l * h l))
    (mul_nonneg (zero_le_one.trans hM1) hS0) fun l _ => by
      rw [P.w289981 (w984532 j l F P w hreg w700477).1 (w365142 l), (w451795 _ _).1]
      refine mul_le_mul ((w984532 j l F P w hreg w700477).2.trans (w616715 hL w ?_)) (hle l)
        (w451795 _ 0).2.2.1 (zero_le_one.trans hM1)
      exact (dvd_prod_of_mem (fun l => w027302 j l) (mem_univ l)).trans
        (dvd_prod_of_mem (fun j => ∏ l, w027302 j l) (mem_univ j))
  simpa using this

end w123210

open w123210 in
theorem w105703 : w123210 := by
  intro hL w552858 w982678 w319278 k _ _ V Y
  obtain ⟨q, s, 𝒜, w713276, -⟩ := w552858 k V Empty Empty.elim
  choose n₀ g hg₀ hgen using fun i => (w319278 k V Y).2 (𝒜.U i)
  clear hg₀
  let H : Fin (q + 1) → Fin (∑ i, n₀ i) → V.K := fun i l => g i l
  have hH : ∀ i, w085055 Y (𝒜.U i) (H i) := fun i =>
    hgen i _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  have w113067 := fun (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (w : w877358 F) =>
    w066109.w369102 𝒜 P (𝒜.covers P.pt) w
  refine ⟨fun F _ _ _ P w => -Real.log (⨆ l, w.norm (P.v080867 (H (w113067 F P w).choose l))),
    fun x => ?_⟩
  obtain ⟨i₀, hx⟩ := 𝒜.covers x
  refine ⟨𝒜.U i₀, _, H i₀, s, 𝒜.t i₀, hx, hH i₀, 𝒜.w817967 i₀, fun N => ?_⟩
  choose M hM using fun i => w407167 hL w982678 w565500 w214354
    w021581 (𝒜.w817967 i₀) (𝒜.w817967 i) (w713276 i₀) (w713276 i) (hH i₀) (hH i) N
  choose M' hM' using fun i => w407167 hL w982678 w565500 w214354
    w021581 (𝒜.w817967 i) (𝒜.w817967 i₀) (w713276 i) (w713276 i₀) (hH i) (hH i₀) N
  refine ⟨∏ i, M i * M' i, fun F _ _ _ P w hP _ w700477 => ?_⟩
  obtain ⟨hc, w922340⟩ := (w113067 F P w).choose_spec
  set c := (w113067 F P w).choose
  have w585943 : ∀ j, w.norm (P.v080867 (𝒜.t c j)) ≤ w.bound N :=
    w922340 i₀ hP _ ((hL F).2.1 w N 1).1 w700477
  have w451795 := (hL F).1 w
  have hdvd : ∀ {m : ℕ+}, m ∣ M c * M' c → w.bound m ≤ w.bound (∏ i, M i * M' i) := fun hm =>
    w616715 hL w (hm.trans (dvd_prod_of_mem (fun i => M i * M' i) (mem_univ c)))
  have h₁ := hM c F P w hP hc w700477 w585943
  have h₂ := hM' c F P w hc hP w585943 w700477
  refine w704614 (Real.iSup_nonneg fun l => (w451795 _ 0).2.2.1)
    (Real.iSup_nonneg fun l => (w451795 _ 0).2.2.1) ((hL F).2.1 w _ 1).1 ?_ ?_
  · exact h₁.trans (mul_le_mul_of_nonneg_right (hdvd (dvd_mul_right _ _))
      (Real.iSup_nonneg fun l => (w451795 _ 0).2.2.1))
  · exact h₂.trans (mul_le_mul_of_nonneg_right (hdvd (dvd_mul_left _ _))
      (Real.iSup_nonneg fun l => (w451795 _ 0).2.2.1))

end w439130.v875870.w604267
