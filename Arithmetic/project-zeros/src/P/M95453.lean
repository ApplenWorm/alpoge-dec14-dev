module
public import P.M95491
public import P.M95674
public import P.M61418
import P.M96762

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w816222
open w903466 w080701 w703576
variable {p m : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} {d : ℕ} {N C C' : w943200 p m}

theorem w707779 (d : ℕ) : low p m d = v930599 (1 : w234091 p m) fun _ : Fin d => m + 1 := by
  rw [low, Finsupp.supported_eq_span_single, v930599]
  simp only [w103036, ← Submodule.span_range_eq_iSup]
  exact congrArg _ (Set.ext fun a => ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, e⟩, fun ⟨l, e⟩ => ⟨l, l.2, e⟩⟩)

theorem w491509 {d d' : ℕ} (h : d ≤ d') : low p m d ≤ low p m d' := by
  exact Finsupp.supported_mono (Set.Iio_subset_Iio h)

theorem w255660 (d : ℕ) : Disjoint (low p m d) (.span _ {v663444 d}) := by
  refine Submodule.disjoint_def.2 fun x hx hx' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx'
  simpa [v663444] using (Finsupp.mem_supported' _ _).1 hx d (lt_irrefl d)

omit [Fact p.Prime] in
private theorem w092910 (d : ℕ) : low p m (d + 1) = .span _ {v663444 d} ⊔ low p m d := by
  rw [low, low, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single,
    ← Submodule.span_insert, ← Set.image_insert_eq]
  congr 2
  ext l
  simp [le_iff_lt_or_eq, or_comm]

theorem w837497 (h : v663444 d ∈ C) : C ⊓ low p m (d + 1) = .span _ {v663444 d} ⊔ C ⊓ low p m d := by
  rw [w092910, inf_comm, sup_inf_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 h),
    inf_comm]

theorem w080244 (h : ∀ l, d ≤ l → v663444 l ∈ C) (h' : ∀ l, d ≤ l → v663444 l ∈ C') :
    (C ⊔ C') ⊓ low p m d = C ⊓ low p m d ⊔ C' ⊓ low p m d := by
  have e : C ⊔ C' = C ⊓ low p m d ⊔ C' ⊓ low p m d ⊔ w278090 1 d := by
    conv_lhs => rw [w024065 h, w024065 h']
    rw [sup_sup_sup_comm, sup_idem]
  rw [e, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (w402691 d).symm.inf_eq_bot, sup_bot_eq]

theorem w791586 (h : N.FG) (C : w943200 p m) : w339841 N C = w339841 N ⊥ - w339841 (N ⊓ C) ⊥ := by
  have e := w069449 (N'' := ⊥) bot_le (inf_le_left : N ⊓ C ≤ N) (.inl h)
  rw [w836639] at e
  linarith

theorem w142290 (h : ∀ l, d ≤ l → v663444 l ∈ C) :
    w339841 ⊤ C = w339841 (low p m d) ⊥ - w339841 (C ⊓ low p m d) ⊥ := by
  have le : w278090 1 d ≤ C := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  have top : (⊤ : w943200 p m) = low p m d ⊔ C :=
    le_antisymm ((w402691 d).sup_eq_top.ge.trans (sup_le_sup_left le _)) le_top
  rw [top, w874460, w791586 (w458535 d), inf_comm (low p m d)]

theorem w682223 (hγ : w727035 p γ) (le : ∀ μ, γ μ ≤ lam) :
    w025060 p γ γ + w025060 p γ (lam • w157580 p - γ) = lam * w254600 p γ := by
  rw [← w298957 hγ.1 ((w925589.smul lam).v121055 hγ.1.1).1 hγ.1, w025060, w254600,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ v383305 p
  · simp [w157580, hμ, add_tsub_cancel_of_le (le μ), mul_comm]
  · simp [hγ.2 μ hμ]

theorem w575947 (l : ℕ) : w369767 (w357546 ι (v663444 l : w617383 p m)) := by
  exact w188164.w081300 ι 1 l

theorem w609851 (s : Finset ℕ) : w380137 fun l : s => w357546 ι (v663444 l : w617383 p m) := by
  exact (w834876.1 (w188164.w925207 ι 1 s)).2

theorem w458115 {l : ℕ} (h : l < d) {y : W.M.F} (hy : v050344 (w357546 ι (v663444 l : w617383 p m)) y) :
    v050344 (w886509 (w490805 (p ^ (m + 1)) ι d)) y := by
  refine hy.mono (w114564.w106474 (w968086 ι ?_))
  exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 h))

theorem w079041 (q d : ℕ) : w490805 q ι (d + 1) = w490805 q ι d ∪ w773382 q ι {d} := by
  rw [w490805, w490805, w773382, Finset.range_add_one, Finset.image_insert, Finset.image_singleton,
    Finset.insert_eq, Finset.union_comm]

theorem w951611 (q d : ℕ) : Disjoint (w490805 q ι d) (w773382 q ι {d}) := by
  exact w258113 (Finset.disjoint_singleton_right.2 (by simp))

theorem w189271 (d : ℕ) : Indep (w357546 ι (v663444 d : w617383 p m)) (w886509 (w490805 (p ^ (m + 1)) ι d)) := by
  exact w188743 (w896041 ι Finsupp.support_single_subset) (w866709 _)
    (w951611 _ d).symm

theorem w308644 (d : ℕ) : w851296 W (w357546 ι (v663444 d : w617383 p m)) = w851296 W (w886509 (w773382 (p ^ (m + 1)) ι {d})) := by
  rw [show w357546 ι (v663444 d : w617383 p m) = v724479 _ (ι d) from w037283 ι d,
    ← (w583069 (v847862 p m) (ι d)).top, w983851, w773382, Finset.image_singleton]

variable [W.IsDense]

theorem w032158 {I : Finset v642603} {x y : W.M.F} (hx : w964890 I x) (hy : w964890 I y)
    (c : ℝ≥0) :
    x ⊞₂ (y ⊞₂ c • w457746 W I) = x ⊞₂ y ⊞₂ c • w457746 W I := by
  exact (w903466.w478944.v084743 (w586972 (w355368 I) c) ((w730631 hx).v391426 c)
    ((w730631 hy).v391426 c)).symm

theorem w122478 {x : ℕ → W.M.F} (hx : ∀ l, w521195 (x l) ∧ v050344 (w357546 ι (v663444 l : w617383 p m)) (x l))
    (d : ℕ) :
    w521195 (w381257 (Finset.range d) x) ∧ v050344 (w886509 (w490805 (p ^ (m + 1)) ι d)) (w381257 (Finset.range d) x) := by
  exact ⟨(w343035 (Z := fun l => w357546 ι (v663444 l : w617383 p m)) (w609851 _)
    fun l _ => w977376 (hx l).1 (hx l).2).1,
    (w140289 _).1.w381257 fun l hl => w458115 (Finset.mem_range.1 hl) (hx l).2⟩

variable (S : w911996 D) (hγ : w727035 p γ)
include hγ

theorem w796235 (h : N ≤ low p m d) : v050344 (w886509 (w490805 (p ^ (m + 1)) ι d)) (S.w975828 γ ι N) := by
  refine (S.w342499 hγ (w938530 (w458535 d) h)).2.1.mono (w114564.w106474
    fun _ _ agree => funext fun a => w968086 ι (fun l hl => ?_) agree)
  exact Finset.mem_range.2 ((Finsupp.mem_supported _ _).1 (h a.2) hl)

theorem w280326 (h : N ≤ low p m d) : w964890 (w490805 (p ^ (m + 1)) ι d) (S.w975828 γ ι N) := by
  exact (w796235 S hγ h).w658189 (w866709 _)

private theorem w287206 {n : ℕ} {E : w131897 → ZMod (p ^ n)} (lam : ℝ≥0) :
    Cone (S.w083519 n E) (S.co γ lam n E) := by
  rw [w911996.co, ← S.w951578]
  exact (Cone.gen (.inl ⟨_, n, (w925589.smul lam).v121055 hγ.1.1, le_rfl, rfl⟩)).box
    (.smul lam (.gen (.inr (.inl rfl))))

omit hγ in
private theorem w111870 {n : ℕ} {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) {x y : W.M.F}
    (hx : Cone (S.w083519 n E) x) (hy : Cone (S.w083519 n E) y) : w227749 E x y :=
  have f := (S.w152097 hE).2
  ⟨(f _ hx).1, (f _ hy).1, (f _ (hx.box hy)).1, (f _ hx).2, (f _ hy).2⟩

theorem w182975 {n : ℕ} {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) :
    w521195 (S.G γ n n E) ∧ v050344 E (S.G γ n n E) := by
  exact (S.w152097 hE).2 _ (.gen (.inl ⟨γ, n, hγ, le_rfl, rfl⟩))

theorem w169297 {n : ℕ} {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) (lam : ℝ≥0) :
    w521195 (S.co γ lam n E) ∧ v050344 E (S.co γ lam n E) := by
  exact (S.w152097 hE).2 _ (w287206 S hγ lam)

theorem w048431 (le : ∀ μ, γ μ ≤ lam) {n : ℕ} {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) :
    w227749 E (S.G γ n n E) (S.co γ lam n E) := by
  exact w111870 S hE (.gen (.inl ⟨γ, n, hγ, le_rfl, rfl⟩)) (w287206 S hγ lam)

theorem w267166 (d : ℕ) : S.w975828 γ ι (low p m d) =
    w381257 (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (w357546 ι (v663444 l : w617383 p m)) := by
  have flat : w517465 (Finset.univ.map (Fin.valEmbedding (n := d)))
      fun l => S.G γ (m + 1) (m + 1) (w357546 ι (v663444 l : w617383 p m)) :=
    w526740 (w609851 _) fun l _ => w182975 S hγ (w575947 l)
  rw [w707779, S.w561859 hγ fun _ => le_rfl, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ,
    flat.map]
  rfl

theorem w681589 (h : N ≤ low p m d) :
    S.w975828 γ ι (.span _ {v663444 d} ⊔ N) = S.G γ (m + 1) (m + 1) (w357546 ι (v663444 d : w617383 p m)) ⊞₂ S.w975828 γ ι N := by
  have mod := S.w807707 (ι := ι) hγ (Submodule.fg_span_singleton (v663444 d : w617383 p m))
    (w938530 (w458535 d) h)
  rw [((w255660 d).symm.mono_right h).eq_bot, S.w953790 hγ, w360789, ← w103036,
    S.w930692 hγ (a := (v663444 d : w617383 p m)) (w601781 1 d) le_rfl, w103036] at mod
  exact mod.symm

theorem w979680 (le : ∀ μ, γ μ ≤ lam) (d : ℕ) :
    S.w975828 γ ι (low p m d) ⊞₂
        w381257 (Finset.range d) (fun l => S.co γ lam (m + 1) (w357546 ι (v663444 l : w617383 p m))) =
      lam • w851296 W (w886509 (w490805 (p ^ (m + 1)) ι d)) := by
  rw [w267166 S hγ, (w343035 (w609851 _) fun l _ => w048431 S hγ le (w575947 l)).2.2,
    w581549 ι (w008213 d), w024786]
  exact w703576.w660159 fun l _ => S.w117004 hγ le (w575947 l)

theorem w404858 (h : N ≤ low p m d) : w025060 p γ (lam • w157580 p - γ) * w339841 N ⊥ ≤
    w530770 (S.w975828 γ ι N) (w381257 (Finset.range d) fun l => S.co γ lam (m + 1) (w357546 ι (v663444 l : w617383 p m))) := by
  have co : w727035 p (lam • w157580 p - γ) := (w925589.smul lam).v121055 hγ.1.1
  have w677027 := fun l (_ : l ∈ Finset.range d) => w111870 S (w575947 (ι := ι) (m := m) l)
    (.gen (.inl ⟨_, _, co, le_rfl, rfl⟩)) (.smul lam (.gen (.inr (.inl rfl))))
  simp only [w911996.co, ← S.w951578]
  rw [← (w343035 (w609851 _) w677027).2.2, ← w267166 S co]
  refine le_trans ?_ (w828581 _ _ _)
  rw [S.w977949 hγ co h]
  linarith [S.w643178 (ι := ι) hγ (w938530 (w458535 d) h)
    ⟨_, (w140289 _).1.w381257 fun l hl => w458115 (Finset.mem_range.1 hl) (w677027 l hl).fix'⟩]

end w357961.w560388.w816222
