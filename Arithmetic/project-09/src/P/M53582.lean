module
public import P.M17540

@[expose] public section

namespace w439130.V.w052580

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma w048498 {n m : ℕ} {S T : Set K} (h : S ⊆ T) {ω : w187923 k K n m}
    (hω : w818004 k n m S ω) : w818004 k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => h (hc a), fun a e i => h (hz a e i), rfl⟩

private lemma w648723 {n m : ℕ} {S : Set K} {ω : w187923 k K n m}
    (hω : w818004 k n m S ω) :
    ∃ G : Finset K, (G : Set K) ⊆ S ∧ w818004 k n m (G : Set K) ω := by
  classical
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  refine ⟨Finset.univ.image c ∪
    Finset.univ.image (fun p : Fin t × Fin m × Fin n => z p.1 p.2.1 p.2.2), ?_, t, c, z, ?_, ?_,
    rfl⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
      exact hc a
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
      exact hz _ _ _
  · intro a
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  · intro a e i
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, e, i), Finset.mem_univ _, rfl⟩)

private lemma w249629 {n m r : ℕ} {S : Set K}
    {ω : Fin r → w187923 k K n m} (hω : ∀ i, w818004 k n m S (ω i)) :
    ∃ G : Finset K, (G : Set K) ⊆ S ∧ ∀ i, w818004 k n m (G : Set K) (ω i) := by
  classical
  choose G w707638 hG using fun i => w648723 (hω i)
  refine ⟨Finset.univ.biUnion G, ?_, fun i => w048498 ?_ (hG i)⟩
  · intro y hy
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hy
    exact w707638 i hi
  · intro y hy
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hy⟩

private def w460909 {ι : Type} (U : Ultrafilter ι) (O : ι → ValuationSubring K) :
    ValuationSubring K where
  carrier := {y | ∀ᶠ j in (U : Filter ι), y ∈ O j}
  mul_mem' := by
    intro a b ha hb
    exact (Filter.Eventually.and ha hb).mono fun j h => mul_mem h.1 h.2
  one_mem' := Filter.Eventually.of_forall fun j => (O j).one_mem
  add_mem' := by
    intro a b ha hb
    exact (Filter.Eventually.and ha hb).mono fun j h => add_mem h.1 h.2
  zero_mem' := Filter.Eventually.of_forall fun j => (O j).zero_mem
  neg_mem' := by
    intro a ha
    exact Filter.Eventually.mono ha fun j h => neg_mem h
  mem_or_inv_mem' := fun y =>
    (Ultrafilter.eventually_or (f := U)).mp
      (Filter.Eventually.of_forall fun j => (O j).mem_or_inv_mem y)

private lemma w074812 (P : Finset K → Prop)
    (hP : ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
      ∃ G, P G ∧ (G : Set K) ⊆ O) :
    ∃ F : Finset (Finset K), (∀ G ∈ F, P G) ∧ ∀ O : ValuationSubring K,
      (∀ a : k, algebraMap k K a ∈ O) → ∃ G ∈ F, (G : Set K) ⊆ O := by
  classical
  by_contra w713276
  have key : ∀ F : Finset (Finset K), ∃ O : ValuationSubring K,
      (∀ a : k, algebraMap k K a ∈ O) ∧ ∀ G ∈ F, P G → ¬ (G : Set K) ⊆ O := by
    intro F
    by_contra h
    push Not at h
    refine w713276 ⟨F.filter P, fun G hG => (Finset.mem_filter.mp hG).2, fun O hO => ?_⟩
    obtain ⟨G, w927910, hPG, w741284⟩ := h O hO
    exact ⟨G, Finset.mem_filter.mpr ⟨w927910, hPG⟩, w741284⟩
  choose O w034648 hO using key
  let U : Ultrafilter (Finset (Finset K)) := Ultrafilter.of Filter.atTop
  let L : ValuationSubring K := w460909 U O
  obtain ⟨G, hPG, w932139⟩ := hP L fun a => Filter.Eventually.of_forall fun F => w034648 F a
  have h1 : ∀ᶠ F in (U : Filter (Finset (Finset K))), (G : Set K) ⊆ O F := by
    have h : ∀ y ∈ G, ∀ᶠ F in (U : Filter (Finset (Finset K))), y ∈ O F := fun y hy => w932139 hy
    exact ((Filter.eventually_all_finset G).mpr h).mono fun F hF y hy => hF y hy
  have h2 : ∀ᶠ F in (U : Filter (Finset (Finset K))), G ∈ F :=
    Ultrafilter.of_le Filter.atTop
      ((Filter.eventually_ge_atTop {G}).mono fun F hF => hF (Finset.mem_singleton_self G))
  obtain ⟨F, w203289, w392273⟩ := (h1.and h2).exists
  exact hO F G w392273 hPG w203289

private noncomputable def w802714 {N : ℕ} (g : Fin N → K) (b : ℕ) : K :=
  ∏ j : Fin N, if b.testBit j then g j else 1

private lemma w285299 {N : ℕ} (g : Fin N → K) : w802714 g 0 = 1 := by
  simp [w802714]

private lemma w148333 {N : ℕ} (g : Fin N → K) (j : Fin N) :
    w802714 g (2 ^ (j : ℕ)) = g j := by
  simp [w802714, Nat.testBit_two_pow, Fin.val_inj]

private lemma w972656 {N : ℕ} {g : Fin N → K} (hg : ∀ j, g j ≠ 0) (b : ℕ) :
    w802714 g b ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split_ifs
  · exact hg j
  · exact one_ne_zero

private lemma w748112 {N : ℕ} (g : Fin N → K) (b : ℕ) (j : Fin N) :
    w802714 g (b ^^^ 2 ^ (j : ℕ)) * (if b.testBit j then g j else 1) =
      w802714 g b * (if b.testBit j then 1 else g j) := by
  unfold w802714
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i : Fin N => if b.testBit i then g i else 1)
      (Finset.mem_univ j)]
  have w220781 : ∏ i ∈ Finset.univ.erase j, (if (b ^^^ 2 ^ (j : ℕ)).testBit i then g i else 1) =
      ∏ i ∈ Finset.univ.erase j, (if b.testBit i then g i else 1) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : (j : ℕ) ≠ i := fun h => Finset.ne_of_mem_erase hi (Fin.ext h.symm)
    simp [Nat.testBit_xor, hij]
  rw [w220781]
  simp only [Nat.testBit_xor, Nat.testBit_two_pow, decide_true, Bool.xor_true]
  cases b.testBit j <;> simp <;> ring

private lemma w147176 {N b : ℕ} (h : b < 2 ^ N) : b < 2 ^ N - 1 + 1 := by
  have := Nat.one_le_two_pow (n := N)
  omega

private noncomputable def w803593 (Y : v827334 k K) {N : ℕ} (g : Fin N → K)
    (hg : ∀ j, g j ≠ 0) (hY : ∀ i, ∃ j, g j = Y.x i) : v827334 k K where
  M := 2 ^ N - 1
  x := fun b => w802714 g b
  x_zero := w285299 g
  x_ne := fun b => w972656 hg b
  w501751 := by
    refine top_le_iff.mp (Y.w501751 ▸ IntermediateField.adjoin.mono _ _ _ ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hY i
    rw [← hj]
    refine ⟨⟨2 ^ (j : ℕ), w147176 (Nat.pow_lt_pow_right (by norm_num) j.2)⟩,
      ?_⟩
    exact w148333 g j

private lemma w130601 (Y : v827334 k K) {N : ℕ} (g : Fin N → K)
    (hg : ∀ j, g j ≠ 0) (hY : ∀ i, ∃ j, g j = Y.x i) (b : Fin (2 ^ N - 1 + 1)) (j : Fin N) :
    (if (b : ℕ).testBit j then (g j)⁻¹ else g j) ∈ (w803593 Y g hg hY).w667821 b := by
  have hb : (b : ℕ) < 2 ^ N := by have := b.2; have := Nat.one_le_two_pow (n := N); omega
  let b' : Fin (2 ^ N - 1 + 1) := ⟨(b : ℕ) ^^^ 2 ^ (j : ℕ), w147176
    (Nat.xor_lt_two_pow hb (Nat.pow_lt_pow_right (by norm_num) j.2))⟩
  have hmem : w802714 g b' / w802714 g b ∈ (w803593 Y g hg hY).w667821 b :=
    Algebra.subset_adjoin ⟨b', rfl⟩
  have hx := w748112 g b j
  have h0 := w972656 hg b
  have w918091 := w972656 hg b'
  split_ifs at hx ⊢ with w473831
  · rw [mul_one] at hx
    rw [← hx, div_mul_cancel_left₀ w918091] at hmem
    exact hmem
  · rw [mul_one] at hx
    rw [hx, mul_div_cancel_left₀ _ h0] at hmem
    exact hmem

private lemma w085835 (Y : v827334 k K) {N : ℕ} (g : Fin N → K)
    (hg : ∀ j, g j ≠ 0) (hY : ∀ i, ∃ j, g j = Y.x i) (b : Fin (2 ^ N - 1 + 1))
    (q : PrimeSpectrum ((w803593 Y g hg hY).w667821 b)) (O : ValuationSubring K)
    (hq : ∀ a : (w803593 Y g hg hY).w667821 b, a ∈ q.asIdeal → (a : K) ∈ O.nonunits)
    (G : Finset K) (hG : ∀ y ∈ G, y ≠ 0 → ∃ j, g j = y) (w741284 : (G : Set K) ⊆ O) :
    (G : Set K) ⊆ (w803593 Y g hg hY).w461946 b q := by
  have w313712 : (1 : (w803593 Y g hg hY).w667821 b) ∉ q.asIdeal :=
    (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top
  intro y hy
  by_cases hy0 : y = 0
  · exact ⟨1, w313712, by simp [hy0]⟩
  obtain ⟨j, rfl⟩ := hG y (Finset.mem_coe.mp hy) hy0
  have hc := w130601 Y g hg hY b j
  split_ifs at hc with w473831
  · refine ⟨⟨(g j)⁻¹, hc⟩, fun hmem => ?_, ?_⟩
    · rcases (ValuationSubring.inv_mem_nonunits_iff (A := O)).mp (hq _ hmem) with h | h
      · exact hg j h
      · exact h (w741284 hy)
    · change (g j)⁻¹ * g j ∈ (w803593 Y g hg hY).w667821 b
      rw [inv_mul_cancel₀ (hg j)]
      exact one_mem _
  · exact ⟨1, w313712, by simpa using hc⟩

theorem w263652 : w960877 := by
  intro k K _ _ _ n m r ω ⟨Y⟩ hω
  classical
  obtain ⟨F, w190408, w366791⟩ := w074812 (k := k)
    (fun G : Finset K => ∀ i, w818004 k n m (G : Set K) (ω i)) fun O hO => by
      obtain ⟨G, w741284, hG⟩ := w249629 fun i => hω i O hO
      exact ⟨G, hG, w741284⟩
  let T : Finset K := (F.biUnion id ∪ Finset.univ.image Y.x).filter (· ≠ 0)
  let g : Fin T.card → K := fun j => (T.equivFin.symm j : K)
  have hg : ∀ j, g j ≠ 0 := fun j => (Finset.mem_filter.mp (T.equivFin.symm j).2).2
  have hT : ∀ y ∈ T, ∃ j, g j = y := fun y hy => ⟨T.equivFin ⟨y, hy⟩, by simp [g]⟩
  have hY : ∀ i, ∃ j, g j = Y.x i := fun i => hT _ (Finset.mem_filter.mpr
    ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), Y.x_ne i⟩)
  refine ⟨w803593 Y g hg hY, fun i b q => ?_⟩
  obtain ⟨O, w287946, w966650⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := ((w803593 Y g hg hY).w667821 b).toSubring) q.asIdeal q.isPrime.ne_top
  obtain ⟨G, w927910, w741284⟩ :=
    w366791 O fun a => w287946 (((w803593 Y g hg hY).w667821 b).algebraMap_mem a)
  refine w048498 (w085835 Y g hg hY b q O
    (fun a ha => w966650 ⟨a, ha, rfl⟩) G (fun y hy hy0 => hT y (Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨G, w927910, hy⟩), hy0⟩)) w741284) (w190408 G w927910 i)

end w439130.V.w052580
