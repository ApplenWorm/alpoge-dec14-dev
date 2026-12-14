module
public import P.M95491
public import P.M95674
public import P.M61418
import P.M96762

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace w357961.w560388.w816222
open w903466 w080701 w703576
variable {p m : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {γ : ℝ → ℝ≥0} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {d : ℕ}
  {N C C' : w943200 p m}

theorem w707779 (d : ℕ) : low p m d = v930599 (1 : w234091 p m) fun _ : Fin d => m + 1 := by
  ext a
  rw [w384319 fun _ => le_rfl, low, Finsupp.mem_supported']
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and, Set.mem_Iio, not_lt]
  rfl

theorem w491509 {d d' : ℕ} (h : d ≤ d') : low p m d ≤ low p m d' :=
  Finsupp.supported_mono (Set.Iio_subset_Iio h)

theorem w255660 (d : ℕ) : Disjoint (low p m d) (.span _ {v663444 d}) :=
  (w402691 d).disjoint.mono_right (Submodule.span_mono (by rintro _ rfl; exact ⟨d, Set.self_mem_Ici, rfl⟩))

theorem w837497 (h : v663444 d ∈ C) : C ⊓ low p m (d + 1) = .span _ {v663444 d} ⊔ C ⊓ low p m d := by
  have e : low p m (d + 1) = .span _ {v663444 d} ⊔ low p m d := by
    rw [low, low, show Set.Iio (d + 1) = {d} ∪ Set.Iio d by ext; simp, Finsupp.supported_union,
      Finsupp.supported_eq_span_single _ {d}, Set.image_singleton]
  rw [e, inf_comm, sup_inf_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 h), inf_comm]

theorem w080244 (h : ∀ l, d ≤ l → v663444 l ∈ C) (h' : ∀ l, d ≤ l → v663444 l ∈ C') :
    (C ⊔ C') ⊓ low p m d = C ⊓ low p m d ⊔ C' ⊓ low p m d := by
  have e : C ⊔ C' = (C ⊓ low p m d ⊔ C' ⊓ low p m d) ⊔ w278090 1 d := by
    rw [sup_sup_distrib_right, ← w024065 h, ← w024065 h']
  rw [e, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right), (w402691 d).symm.inf_eq_bot, sup_bot_eq]

theorem w791586 (h : N.FG) (C : w943200 p m) : w339841 N C = w339841 N ⊥ - w339841 (N ⊓ C) ⊥ := by
  rw [w069449 bot_le (inf_le_left : N ⊓ C ≤ N) (.inl h), w836639, add_sub_cancel_right]

theorem w142290 (h : ∀ l, d ≤ l → v663444 l ∈ C) : w339841 ⊤ C = w339841 (low p m d) ⊥ - w339841 (C ⊓ low p m d) ⊥ := by
  have top : low p m d ⊔ C = ⊤ :=
    top_le_iff.1 ((w402691 d).sup_eq_top.ge.trans (sup_le_sup_left (le_sup_right.trans (w024065 h).ge) _))
  rw [← top, w874460, w791586 (w458535 d), inf_comm]

theorem w682223 (hγ : w727035 p γ) (le : ∀ μ, γ μ ≤ lam) :
    w025060 p γ γ + w025060 p γ (lam • w157580 p - γ) = lam * w254600 p γ := by
  rw [← w298957 hγ.1 ((w925589.smul lam).v121055 hγ.1.1).1 hγ.1, w025060, w254600, ← MeasureTheory.integral_const_mul]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ : μ ∈ v383305 p
  · simp [w157580, hμ, add_tsub_cancel_of_le (le μ), mul_comm]
  · simp [hγ.2 μ hμ]

theorem w575947 (l : ℕ) : w369767 (w357546 ι (v663444 l : w617383 p m)) := w266779 ι 1 l

theorem w609851 (s : Finset ℕ) : w380137 fun l : s => w357546 ι (v663444 l : w617383 p m) :=
  (w834876.1 (w188164.w925207 ι (1 : w234091 p m) s)).2

theorem w458115 {l : ℕ} (h : l < d) {y : W.M.F} (hy : v050344 (w357546 ι (v663444 l : w617383 p m)) y) :
    v050344 (w886509 (w490805 (p ^ (m + 1)) ι d)) y :=
  hy.mono (w945478 (w968086 ι (Finsupp.support_single_subset.trans (by simpa using h))))

theorem w079041 (q d : ℕ) : w490805 q ι (d + 1) = w490805 q ι d ∪ w773382 q ι {d} := by
  rw [w490805, w490805, ← Finset.image_union, Finset.range_add_one, Finset.insert_eq, Finset.union_comm]

theorem w951611 (q d : ℕ) : Disjoint (w490805 q ι d) (w773382 q ι {d}) := w258113 (by simp)

theorem w189271 (d : ℕ) : Indep (w357546 ι (v663444 d : w617383 p m)) (w886509 (w490805 (p ^ (m + 1)) ι d)) :=
  w188743 (w896041 ι (s := {d}) Finsupp.support_single_subset) (w866709 _)
    (w951611 _ d).symm

theorem w308644 (d : ℕ) : w851296 W (w357546 ι (v663444 d : w617383 p m)) = w851296 W (w886509 (w773382 (p ^ (m + 1)) ι {d})) := by
  rw [w120432, w703576.w068635, w357546, w037283, ← (w583069 (v847862 p m) _).top, w983851]

variable [W.IsDense]

theorem w032158 {I : Finset v642603} {x y : W.M.F} (hx : w964890 I x) (hy : w964890 I y) (c : ℝ≥0) :
    x ⊞₂ (y ⊞₂ c • w457746 W I) = x ⊞₂ y ⊞₂ c • w457746 W I :=
  (w903466.w478944.v084743 (w586972 (w355368 I) c) ((w730631 hx).v391426 c) ((w730631 hy).v391426 c)).symm

theorem w122478 {x : ℕ → W.M.F} (hx : ∀ l, w521195 (x l) ∧ v050344 (w357546 ι (v663444 l : w617383 p m)) (x l)) (d : ℕ) :
    w521195 (w381257 (Finset.range d) x) ∧ v050344 (w886509 (w490805 (p ^ (m + 1)) ι d)) (w381257 (Finset.range d) x) :=
  ⟨(w343035 (Z := fun l => w357546 ι (v663444 l : w617383 p m)) (w609851 _) fun l _ => w977376 (hx l).1 (hx l).2).1,
    (w140289 _).1.w381257 fun l hl => w458115 (Finset.mem_range.1 hl) (hx l).2⟩

variable (S : w911996 D) (hγ : w727035 p γ)
include hγ

theorem w796235 (h : N ≤ low p m d) : v050344 (w886509 (w490805 (p ^ (m + 1)) ι d)) (S.w975828 γ ι N) :=
  (S.w342499 hγ (w938530 (w458535 d) h)).2.1.mono (w945478 (w673890 h))

theorem w280326 (h : N ≤ low p m d) : w964890 (w490805 (p ^ (m + 1)) ι d) (S.w975828 γ ι N) :=
  (w796235 S hγ h).w658189 (w866709 _)

theorem w182975 {n : ℕ} {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) : w521195 (S.G γ n n E) ∧ v050344 E (S.G γ n n E) :=
  ⟨(S.w907751 hγ le_rfl).w252960 E hE, (S.w907751 hγ le_rfl).eqv.v062926 hE⟩

theorem w169297 {n : ℕ} {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) (lam : ℝ≥0) :
    w521195 (S.co γ lam n E) ∧ v050344 E (S.co γ lam n E) :=
  ⟨(S.w994413 hγ lam n).w252960 E hE, (S.w994413 hγ lam n).eqv.v062926 hE⟩

theorem w048431 (le : ∀ μ, γ μ ≤ lam) {n : ℕ} {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) :
    w227749 E (S.G γ n n E) (S.co γ lam n E) :=
  ⟨(w182975 S hγ hE).1, (w169297 S hγ hE lam).1, S.w117004 hγ le hE ▸ (w386961 hE.1).smul lam, (w182975 S hγ hE).2,
    (w169297 S hγ hE lam).2⟩

theorem w267166 (d : ℕ) : S.w975828 γ ι (low p m d) =
    w381257 (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (w357546 ι (v663444 l : w617383 p m)) := by
  have flat : w517465 (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (w357546 ι (v663444 l : w617383 p m)) :=
    w526740 (Z := fun l => w357546 ι (v663444 l : w617383 p m)) (w609851 _) fun l _ => w182975 S hγ (w575947 l)
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ] at flat ⊢
  rw [flat.map, w707779, S.w561859 hγ fun _ => le_rfl]
  rfl

theorem w681589 (h : N ≤ low p m d) :
    S.w975828 γ ι (.span _ {v663444 d} ⊔ N) = S.G γ (m + 1) (m + 1) (w357546 ι (v663444 d : w617383 p m)) ⊞₂ S.w975828 γ ι N := by
  rw [← S.w930692 hγ (show w820074 (v663444 d : w617383 p m) from w601781 1 d) le_rfl, w103036,
    S.w807707 hγ (Submodule.fg_span_singleton _) (w938530 (w458535 d) h),
    ((w255660 d).symm.mono_right h).eq_bot, S.w953790 hγ, w360789]

theorem w979680 (le : ∀ μ, γ μ ≤ lam) (d : ℕ) :
    S.w975828 γ ι (low p m d) ⊞₂ w381257 (Finset.range d) (fun l => S.co γ lam (m + 1) (w357546 ι (v663444 l : w617383 p m))) =
      lam • w851296 W (w886509 (w490805 (p ^ (m + 1)) ι d)) := by
  rw [w267166 S hγ, w581549 ι (w008213 d : w666990.w231743 (1 : w234091 p m) d), w024786,
    (w343035 (Z := fun l => w357546 ι (v663444 l : w617383 p m)) (w609851 _) fun l _ => w048431 S hγ le (w575947 l)).2.2]
  exact w703576.w660159 fun l _ => S.w117004 hγ le (w575947 l)

theorem w404858 (h : N ≤ low p m d) : w025060 p γ (lam • w157580 p - γ) * w339841 N ⊥ ≤
    w530770 (S.w975828 γ ι N) (w381257 (Finset.range d) fun l => S.co γ lam (m + 1) (w357546 ι (v663444 l : w617383 p m))) := by
  have hγ' : w727035 p (lam • w157580 p - γ) := (w925589.smul lam).v121055 hγ.1.1
  have w678324 : ∀ l, w521195 (lam • w433116 D (m + 1) (w357546 ι (v663444 l : w617383 p m))) ∧
      v050344 (w357546 ι (v663444 l : w617383 p m)) (lam • w433116 D (m + 1) (w357546 ι (v663444 l : w617383 p m))) := fun l =>
    ⟨((w911996.w810188 (D := D) _).w252960 _ (w575947 l)).smul lam,
      (w140289 _).1.smul lam _ ((w911996.w810188 (D := D) _).eqv.v062926 (w575947 l))⟩
  have w210605 : ∀ E, S.G (lam • w157580 p - γ) (m + 1) (m + 1) E ⊞₂ lam • w433116 D (m + 1) E = S.co γ lam (m + 1) E :=
    fun E => by rw [S.w951578]; rfl
  have split := (w343035 (s := Finset.range d) (Z := fun l => w357546 ι (v663444 l : w617383 p m)) (w609851 _) fun l _ =>
    ⟨(w182975 S hγ' (w575947 l)).1, (w678324 l).1, w210605 _ ▸ (w169297 S hγ (w575947 l) lam).1,
      (w182975 S hγ' (w575947 l)).2, (w678324 l).2⟩).2.2
  simp only [w210605] at split
  rw [← split, ← w267166 S hγ', ← S.w977949 hγ hγ' h]
  exact (le_add_of_nonneg_right
    (S.w643178 hγ (w938530 (w458535 d) h) ⟨_, (w122478 w678324 d).2⟩)).trans (w828581 _ _ _)

end w357961.w560388.w816222
