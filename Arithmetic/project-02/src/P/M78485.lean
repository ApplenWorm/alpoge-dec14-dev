import P.M76460
import P.M51342

noncomputable section

namespace w439130.w893729.v024315.w998314

open Module w902588
open scoped NNReal

theorem w475621 (s : ℕ → ℝ) (n : ℕ) (k c : ℝ) (hc : 0 ≤ c)
    (hmono : ∀ i, i + 1 < n → s (i + 1) ≤ s i + c)
    (hpre : ∀ j ≤ n, ∑ i ∈ Finset.range j, s i ≤ k) :
    ∑ i ∈ Finset.range n, max 0 (s i) ≤ k + n * n * c := by
  classical
  by_cases h : ∃ j, j < n ∧ s j < 0
  · have hj : Nat.find h < n ∧ s (Nat.find h) < 0 := Nat.find_spec h
    set j := Nat.find h
    have hlt : ∀ i < j, 0 ≤ s i := fun i hi => by
      have := Nat.find_min h hi
      push Not at this
      exact this (hi.trans hj.1)
    have w846333 : ∀ i, j ≤ i → i < n → s i ≤ s j + ((i - j : ℕ) : ℝ) * c := by
      intro i hji
      induction i, hji using Nat.le_induction with
      | base => intro _; simp
      | succ i hji ih =>
        intro w660186
        have h1 := hmono i w660186
        have h2 := ih (by omega)
        have h3 : ((i + 1 - j : ℕ) : ℝ) = ((i - j : ℕ) : ℝ) + 1 := by
          rw [show i + 1 - j = (i - j) + 1 by omega]; push_cast; ring
        rw [h3]; linarith
    rw [← Finset.sum_range_add_sum_Ico _ hj.1.le]
    have h1 : ∑ i ∈ Finset.range j, max 0 (s i) = ∑ i ∈ Finset.range j, s i :=
      Finset.sum_congr rfl fun i hi => max_eq_right (hlt i (Finset.mem_range.1 hi))
    have h2 : ∑ i ∈ Finset.Ico j n, max 0 (s i) ≤ ∑ _i ∈ Finset.Ico j n, (n * c : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hji, w660186⟩ := Finset.mem_Ico.1 hi
      have hg := w846333 i hji w660186
      have hb : ((i - j : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : i - j ≤ n)
      have hb' := mul_le_mul_of_nonneg_right hb hc
      exact max_le (by positivity) (by linarith [hj.2])
    have h3 : ∑ _i ∈ Finset.Ico j n, (n * c : ℝ) ≤ n * (n * c) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h4 := hpre j hj.1.le
    rw [h1]
    nlinarith
  · push Not at h
    have h1 : ∑ i ∈ Finset.range n, max 0 (s i) = ∑ i ∈ Finset.range n, s i :=
      Finset.sum_congr rfl fun i hi => max_eq_right (h i (Finset.mem_range.1 hi))
    rw [h1]
    have h2 := hpre n le_rfl
    have h3 : 0 ≤ (n : ℝ) * n * c := by positivity
    linarith

theorem w569218 {V : Type} (e : ℕ → V) (i : ℕ) : Set.range (fun j : Fin i => e j) = e '' {j | j < i} := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, j.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

variable (Ω) in
def w822578 (e : ℕ → V) (i : ℕ) : Submodule Ω V := Submodule.span Ω (e '' {j | j < i})

theorem w781647 (e : ℕ → V) : w822578 Ω e 0 = ⊥ := by simp [w822578]

theorem w571904 (e : ℕ → V) (i : ℕ) : w822578 Ω e (i + 1) = w822578 Ω e i ⊔ Ω ∙ e i := by
  have : e '' {j | j < i + 1} = insert (e i) (e '' {j | j < i}) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact Or.inr ⟨j, h, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨i, Nat.lt_succ_self i, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
  rw [w822578, w822578, this, Submodule.span_insert, sup_comm]

theorem w994539 (e : ℕ → V) {i j : ℕ} (h : i ≤ j) : w822578 Ω e i ≤ w822578 Ω e j :=
  Submodule.span_mono (Set.image_mono fun _ hx => lt_of_lt_of_le hx h)

theorem w660914 {e e' : ℕ → V} {i : ℕ} (h : ∀ j < i, e j = e' j) : w822578 Ω e i = w822578 Ω e' i := by
  simp only [w822578]
  congr 1
  exact Set.image_congr fun j hj => h j hj

theorem w551028 {e : ℕ → V} {i : ℕ} {W : Submodule Ω V} (h : ∀ j < i, e j ∈ W) : w822578 Ω e i ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact h j hj)

theorem w474438 {e : ℕ → V} {i : ℕ} (h : LinearIndependent Ω (fun j : Fin i => e j)) :
    finrank Ω (w822578 Ω e i) = i := by
  rw [w822578, ← w569218, finrank_span_eq_card h, Fintype.card_fin]

theorem w399208 {e : ℕ → V} {i m : ℕ} (h : LinearIndependent Ω (fun j : Fin m => e j)) (hi : i ≤ m) :
    LinearIndependent Ω (fun j : Fin i => e j) :=
  h.comp (Fin.castLE hi) (Fin.castLE_injective hi)

theorem w094119 (W : Submodule Ω V) [FiniteDimensional Ω W] (d : Submodule Ω V → ℝ) (k δ : ℝ)
    (hk : ∀ U ≤ W, d U ≤ k) (hδ : 0 < δ) : ∀ m ≤ finrank Ω W, ∃ e : ℕ → V, (∀ i < m, e i ∈ W) ∧
      LinearIndependent Ω (fun i : Fin m => e i) ∧
      ∀ i < m, ∀ v ∈ W, v ∉ w822578 Ω e i → d (w822578 Ω e i ⊔ Ω ∙ v) ≤ d (w822578 Ω e (i + 1)) + δ := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨0, by simp, linearIndependent_empty_type, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨e, hW, hli, hmax⟩ := ih (by omega)
    have w456188 : w822578 Ω e m ≤ W := w551028 hW
    have hlt : w822578 Ω e m < W := by
      refine lt_of_le_of_ne w456188 fun h => ?_
      have := w474438 hli
      rw [h] at this
      omega
    obtain ⟨v₀, w700529, w982662⟩ := SetLike.exists_of_lt hlt
    let S : Set ℝ := {x | ∃ v ∈ W, v ∉ w822578 Ω e m ∧ x = d (w822578 Ω e m ⊔ Ω ∙ v)}
    have hS : S.Nonempty := ⟨_, v₀, w700529, w982662, rfl⟩
    have w773264 : BddAbove S := ⟨k, by
      rintro _ ⟨v, w573381, -, rfl⟩
      exact hk _ (sup_le w456188 ((Submodule.span_singleton_le_iff_mem _ _).2 w573381))⟩
    obtain ⟨_, ⟨v, w002246, w057364, rfl⟩, w573381⟩ := exists_lt_of_lt_csSup hS (sub_lt_self (sSup S) hδ)
    have w536946 : ∀ i < m, Function.update e m v i = e i := fun i hi =>
      Function.update_of_ne (Nat.ne_of_lt hi) _ _
    have hnew : Function.update e m v m = v := Function.update_self _ _ _
    have hpre : ∀ i ≤ m, w822578 Ω (Function.update e m v) i = w822578 Ω e i := fun i hi =>
      w660914 fun j hj => w536946 j (by omega)
    refine ⟨Function.update e m v, fun i hi => ?_, ?_, fun i hi u hu hnot => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [w536946 i hi]; exact hW i hi
      · rw [hnew]; exact w002246
    · have w990265 : (fun i : Fin (m + 1) => Function.update e m v i) =
          Fin.snoc (fun i : Fin m => e i) v := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          exact w536946 i i.2
      rw [w990265]
      refine linearIndependent_finSnoc.2 ⟨hli, ?_⟩
      rw [w569218]
      exact w057364
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hpre i hi.le] at hnot ⊢
        rw [hpre (i + 1) hi]
        exact hmax i hi u hu hnot
      · rw [hpre i le_rfl] at hnot ⊢
        rw [w571904, hpre i le_rfl, hnew]
        have := le_csSup w773264 ⟨u, hu, hnot, rfl⟩
        linarith

end w439130.w893729.v024315.w998314

namespace w439130.w893729.v024315.w998314

open Module w902588
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem w936693 (U : Submodule Ω V) (j : Fin (finrank Ω U)) : v929462 U j ∈ U := by
  unfold v929462
  split_ifs <;> simp

theorem w986376 {ν ν' : w267866 L t → V → ℝ≥0} {U : Submodule Ω V}
    (h : ∀ b, ∀ x ∈ U, ν b x = ν' b x) : w180682 ν U = w180682 ν' U := by
  unfold w180682 w907786
  congr 1
  funext b
  congr 2
  funext g
  exact Finset.prod_congr rfl fun i _ =>
    h b _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (w936693 U j))

theorem w390442 (w544947 : w476863 L t) (ν : w267866 L t → V → ℝ≥0) : w180682 ν (⊥ : Submodule Ω V) = 0 := by
  have h : ∀ (r : ℕ) (e : Fin r → V) (b : w267866 L t), r = 0 → w907786 Ω (ν b) e = 1 := by
    rintro r e b rfl
    simp [w907786]
  calc w180682 ν (⊥ : Submodule Ω V) = v463997 (fun b : w267866 L t => w553964 (b.1 1)) := by
        unfold w180682
        congr 1
        funext b
        rw [h _ _ b (finrank_bot Ω V), map_one]
    _ = 0 := (w544947.product 1 one_ne_zero).2

theorem w887703 {V' : Type} [AddCommGroup V'] [Module Ω V'] (ν : V → ℝ≥0) (f : V →ₗ[Ω] V')
    {W₁ W₂ : Submodule Ω V} (h12 : W₁ ≤ W₂) (hk : W₂ ⊓ LinearMap.ker f ≤ W₁) {y : V'}
    (hy : y ∈ W₁.map f) : v687809 ν f W₁ y = v687809 ν f W₂ y := by
  obtain ⟨w, hw, rfl⟩ := hy
  unfold v687809
  congr 1
  ext s
  constructor
  · rintro ⟨v, w573381, hfv, rfl⟩
    exact ⟨v, h12 w573381, hfv, rfl⟩
  · rintro ⟨v, w573381, hfv, rfl⟩
    refine ⟨v, ?_, hfv, rfl⟩
    have : v - w ∈ W₂ ⊓ LinearMap.ker f :=
      Submodule.mem_inf.2 ⟨W₂.sub_mem w573381 (h12 hw), LinearMap.mem_ker.2 (by rw [map_sub, hfv, sub_self])⟩
    simpa using W₁.add_mem (hk this) hw

theorem w405602 (la : w900823) (hb : v696127 L t) {ν : w267866 L t → V → ℝ≥0} {W : Submodule Ω V}
    (hA : w092911 ν W) {δ : ℝ} (hδ : 0 < δ) {e : ℕ → V} {i : ℕ} (hW : w822578 Ω e (i + 1 + 1) ≤ W)
    (hli : LinearIndependent Ω (fun j : Fin (i + 1 + 1) => e j))
    (hmax : ∀ v ∈ W, v ∉ w822578 Ω e i → w180682 ν (w822578 Ω e i ⊔ Ω ∙ v) ≤ w180682 ν (w822578 Ω e (i + 1)) + δ) :
    w180682 ν (w822578 Ω e (i + 1 + 1)) - w180682 ν (w822578 Ω e (i + 1)) ≤
      w180682 ν (w822578 Ω e (i + 1)) - w180682 ν (w822578 Ω e i) + 4 * δ := by
  set A := w822578 Ω e i
  set A₂ := w822578 Ω e (i + 1 + 1)
  have w362573 : A ≤ A₂ := w994539 e (by omega)
  have D := la.degree L Ω t hb V (V ⧸ A) V
  have D' := la.degree L Ω t hb (V ⧸ A) V V
  have hA₂ : w092911 ν A₂ := D.sub ν W A₂ hA hW
  have w441061 : A₂ ⊓ LinearMap.ker A.mkQ = A := by rw [Submodule.ker_mkQ]; exact inf_eq_right.2 w362573
  obtain ⟨hq, w795580⟩ := D.w720259 ν A.mkQ A₂ hA₂
  rw [w441061] at w795580
  have : FiniteDimensional Ω A₂ := FiniteDimensional.span_of_finite Ω ((Set.finite_lt_nat _).image e)
  have hfin : finrank Ω (A₂.map A.mkQ) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker (A.mkQ.domRestrict A₂)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
      (Submodule.comapSubtypeEquivOfLe w362573).finrank_eq, w474438 hli,
      w474438 (w399208 hli (by omega))] at h
    omega
  have w713276 : A₂.map A.mkQ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hfin
    omega
  obtain ⟨y, hy, hy0, w740289⟩ := D'.small _ _ δ hq w713276 hδ
  obtain ⟨v, w433331, rfl⟩ := hy
  have w057364 : v ∉ A := fun h => hy0 (by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact h)
  have w002246 : v ∈ W := hW w433331
  have w739831 : A ⊔ Ω ∙ v ≤ W := sup_le (w362573.trans hW) ((Submodule.span_singleton_le_iff_mem _ _).2 w002246)
  have w017074 : A ⊔ Ω ∙ v ≤ A₂ := sup_le w362573 ((Submodule.span_singleton_le_iff_mem _ _).2 w433331)
  have hB : w092911 ν (A ⊔ Ω ∙ v) := D.sub ν W _ hA w739831
  obtain ⟨-, w391557⟩ := D.w720259 ν A.mkQ _ hB
  have w990920 : (A ⊔ Ω ∙ v) ⊓ LinearMap.ker A.mkQ = A := by
    rw [Submodule.ker_mkQ]; exact inf_eq_right.2 le_sup_left
  rw [w990920] at w391557
  have w965426 : (A ⊔ Ω ∙ v).map A.mkQ = Ω ∙ A.mkQ v := by
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_span, Set.image_singleton]
  have hcong : w180682 (fun b => v687809 (ν b) A.mkQ (A ⊔ Ω ∙ v)) ((A ⊔ Ω ∙ v).map A.mkQ) =
      w180682 (fun b => v687809 (ν b) A.mkQ A₂) ((A ⊔ Ω ∙ v).map A.mkQ) :=
    w986376 fun b y hy => w887703 (ν b) A.mkQ w017074 (by rw [w441061]; exact le_sup_left) hy
  rw [w965426] at hcong
  obtain ⟨-, w706694⟩ := D'.line _ _ (A.mkQ v) hq (Submodule.mem_map_of_mem w433331) hy0
  rw [w965426] at w391557
  have h2 : ((finrank Ω (A₂.map A.mkQ) : ℕ) : ℝ) = 2 := by rw [hfin]; norm_num
  rw [h2, w795580] at w740289
  have hm := hmax v w002246 w057364
  linarith

end w439130.w893729.v024315.w998314

namespace w439130.w893729.v024315

open Module w902588 w998314
open scoped NNReal

theorem w351710 : w768000 := by
  intro w537204 L Ω _ _ _ t hb V _ _ ν W k ε hA hk hε
  have la := w537204.w246212
  have : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, he, -⟩ := hA
    rw [← he]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  set n := finrank Ω W
  set δ := ε / (4 * ((n : ℝ) * n + 1)) with w930953
  have hδ : 0 < δ := by positivity
  obtain ⟨e, w706962, hli, hmax⟩ := w094119 W (w180682 ν) k δ hk hδ n le_rfl
  have w746865 : ∀ j ≤ n, w822578 Ω e j ≤ W := fun j hj => w551028 fun i hi => w706962 i (by omega)
  refine ⟨n, fun i => e i, hli, ?_, ?_⟩
  · rw [w569218]
    exact Submodule.eq_of_le_of_finrank_eq (w746865 n le_rfl) (w474438 hli)
  · have w102701 : ∀ i : Fin n, (fun j : Fin n => e j) '' {j | j ≤ i} = e '' {j | j < (i : ℕ) + 1} := by
      intro i
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.1 hj), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj' : j < (i : ℕ) + 1 := hj
        have hi := i.2
        exact ⟨⟨j, by omega⟩, Fin.le_iff_val_le_val.2 (show j ≤ (i : ℕ) by omega), rfl⟩
    have w570990 : ∀ i : Fin n, (fun j : Fin n => e j) '' {j | j < i} = e '' {j | j < (i : ℕ)} := by
      intro i
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, Fin.lt_def.1 hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj' : j < (i : ℕ) := hj
        have hi := i.2
        exact ⟨⟨j, by omega⟩, Fin.lt_def.2 (show j < (i : ℕ) by omega), rfl⟩
    have w424931 : ∀ i : Fin n, v791119 (Ω := Ω) ν (fun j : Fin n => e j) i =
        w180682 ν (w822578 Ω e ((i : ℕ) + 1)) - w180682 ν (w822578 Ω e i) := by
      intro i
      simp only [v791119]
      rw [w102701, w570990]
      rfl
    let s : ℕ → ℝ := fun i => w180682 ν (w822578 Ω e (i + 1)) - w180682 ν (w822578 Ω e i)
    have hsum : ∑ i, max 0 (v791119 (Ω := Ω) ν (fun j : Fin n => e j) i) =
        ∑ i ∈ Finset.range n, max 0 (s i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => max 0 (s i)) n]
      exact Finset.sum_congr rfl fun i _ => by rw [w424931 i]
    have hmono : ∀ i, i + 1 < n → s (i + 1) ≤ s i + 4 * δ := fun i hi =>
      w405602 la hb hA hδ (w746865 _ (by omega)) (w399208 hli (by omega)) (hmax i (by omega))
    have hpre : ∀ j ≤ n, ∑ i ∈ Finset.range j, s i ≤ k := by
      intro j hj
      rw [Finset.sum_range_sub (fun i => w180682 ν (w822578 Ω e i)) j, w781647,
        w390442 (la.mean L Ω t hb) ν, sub_zero]
      exact hk _ (w746865 j hj)
    have hbound := w475621 s n k (4 * δ) (by positivity) hmono hpre
    have h4 : 4 * δ * ((n : ℝ) * n + 1) = ε := by
      rw [w930953]
      field_simp
    have h5 : (n : ℝ) * n * (4 * δ) = ε - 4 * δ := by rw [← h4]; ring
    rw [hsum]
    linarith

end w439130.w893729.v024315
