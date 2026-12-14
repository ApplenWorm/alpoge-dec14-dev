module
public import P.M58821

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w910661)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}
namespace w151609
theorem w176721 : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
theorem w903274 (n : ℕ) (hn : n < p) : w117678 p 0 ((n : ℕ) : ZMod (p ^ (j + 1))) = n := by
  have : n < p ^ (j + 1) := hn.trans_le (Nat.le_self_pow j.succ_ne_zero p)
  simp [w117678, ZMod.val_natCast, Nat.mod_eq_of_lt this]
theorem w654768 (c : ZMod p) : w117678 p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  rw [w903274 _ (ZMod.val_lt c), ZMod.natCast_zmod_val]
theorem w688438 (l : ℕ) : w135277 (v663444 l : w617383 p j) = Finsupp.single l 1 := by
  simpa [w135277, v663444] using
    congrArg (Finsupp.single l) (w903274 (p := p) (j := j) 1 (Fact.out : p.Prime).one_lt)
theorem w486378 (a b : w617383 p j) : w135277 (a + b) = w135277 a + w135277 b :=
  Finsupp.ext fun l => by simp [w135277, w142077]
theorem w740991 (c : ZMod (p ^ (j + 1))) (a : w617383 p j) : w135277 (c • a) = w117678 p 0 c • w135277 a :=
  Finsupp.ext fun l => by simp [w135277, w197875]
theorem w447268 (d : v954643 p) : ∃ a : w617383 p j, w135277 a = d :=
  ⟨d.mapRange (fun c => ((c.val : ℕ) : ZMod (p ^ (j + 1)))) (by simp),
    Finsupp.ext fun l => by
      rw [w135277, Finsupp.mapRange_apply, Finsupp.mapRange_apply]; exact w654768 _⟩
theorem w841282 (g : w234091 p j) : ∃ c : w921064 p, ∀ a, c.1 (w135277 a) = w135277 (g.1 a) := by
  obtain ⟨b, -, hb, -⟩ := w045009 (p := p) (n := j)
  exact ⟨⟨(b g).1, (b g).2⟩, hb g⟩
omit [Fact p.Prime] in
theorem w981806 (l : ℕ) : v099498 (1 : w234091 p j) l = v663444 l := rfl
theorem w479567 (g : w234091 p j) (i : ℕ) : w135277 (v099498 g i) ≠ 0 := by
  obtain ⟨c, hc⟩ := w841282 g
  rw [v099498, ← hc, w688438]
  exact (LinearEquiv.map_ne_zero_iff _).2 (Finsupp.single_ne_zero.2 one_ne_zero)
theorem w598981 {i i' : ℕ} (h : i ≠ i') :
    LinearIndependent (ZMod p) ![(Finsupp.single i 1 : v954643 p), Finsupp.single i' 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := Finsupp.ext_iff.1 hst i
  have h2 := Finsupp.ext_iff.1 hst i'
  simp [h, Ne.symm h] at h1 h2
  exact ⟨h1, h2⟩
theorem w185914 {i : ℕ} {a : w617383 p j} (ha : ¬ w509259 p i (w135277 a)) :
    ∃ g : w234091 p j, v099498 g i = a ∧ ∀ l < i, v099498 g l = v663444 l := by
  let v : Fin (i + 1) → w617383 p j := Fin.snoc (fun k : Fin i => v663444 k) a
  have w573381 : (fun k => w135277 (v k)) =
      Fin.snoc (fun k : Fin i => (Finsupp.single (k : ℕ) 1 : v954643 p)) (w135277 a) := by
    funext k
    exact Fin.lastCases (by simp [v]) (fun k => by simp [v, w688438]) k
  have indep : LinearIndependent (ZMod p) fun k => w135277 (v k) := by
    rw [w573381, linearIndependent_finSnoc]
    refine ⟨Finsupp.basisSingleOne.linearIndependent.comp (fun k : Fin i => (k : ℕ))
      Fin.val_injective,
      fun mem => ha (Finset.coe_subset.1 ((Finsupp.mem_supported _ _).1
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun k =>
          Finsupp.single_mem_supported _ _ (by simp)) mem)))⟩
  obtain ⟨g, hg⟩ := w911203 v indep Fin.valEmbedding
  refine ⟨g, ?_, fun l hl => ?_⟩
  · simpa [v] using hg (Fin.last i)
  · have := hg (Fin.castSucc ⟨l, hl⟩)
    simp only [v, Fin.snoc_castSucc] at this
    exact this
theorem w065005 {d : v954643 p} : w509259 p 0 d ↔ d = 0 := by
  simp [w509259, Finset.subset_empty]
theorem w359419 {i : ℕ} {d : v954643 p} (h : ¬ w509259 p i d) : d ≠ 0 := by
  rintro rfl
  exact h (by simp [w509259])
theorem w080288 {a : w617383 p j} (ha : w135277 a ≠ 0) : ∃ g : w234091 p j, v099498 g 0 = a := by
  obtain ⟨g, hg, -⟩ := w185914 (i := 0) (a := a) (by rwa [w065005])
  exact ⟨g, hg⟩
theorem w571722 {R : Type} [Zero R] (a : ℕ →₀ R) :
    ∀ᶠ n in atTop, a.support ⊆ Finset.range n :=
  eventually_atTop.2 ⟨a.support.sup id + 1, fun _ hn _ hx =>
    Finset.mem_range.2 ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)).trans_le hn)⟩
theorem w299170 {d : v954643 p} {n : ℕ} (h : d.support ⊆ Finset.range n) :
    Submodule.span (ZMod p) {d} ≤ w691908 p n :=
  (Submodule.span_singleton_le_iff_mem _ _).2
    ((Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 h))
theorem w186072 (d : v954643 p) : ∀ᶠ n in atTop, Submodule.span (ZMod p) {d} ≤ w691908 p n :=
  (w571722 d).mono fun _ h => w299170 h
theorem w823771 (i : ℕ) : w736061 p (Finsupp.lapply i) := by
  refine ⟨fun h => ?_, eventually_atTop.2 ⟨i + 1, fun n hn => ?_⟩⟩
  · have := LinearMap.congr_fun h (Finsupp.single i 1)
    simp at this
  · simp [e, Finsupp.single_apply]
    omega
theorem w261796 {d : v954643 p} (hd : d ≠ 0) : ∃ φ : w042895 p, w736061 p φ ∧ φ d ≠ 0 := by
  obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
  exact ⟨Finsupp.lapply l, w823771 l, by simpa using hl⟩
theorem w736061.v142046 {φ : w042895 p} (hφ : w736061 p φ) :
    ∀ᶠ d in atTop, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 :=
  eventually_forall_ge_atTop.2 hφ.2
private theorem w229394 {φ : w042895 p} {i : ℕ} (hφ : w910661 p i φ) {d : v954643 p}
    (hd : d.support ⊆ Finset.range i) : φ d = 0 := by
  rw [← Finsupp.sum_single d, Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun k hk => by
    rw [← Finsupp.smul_single_one, map_smul, hφ k (Finset.mem_range.1 (hd hk)), _root_.smul_zero]
theorem w575386 {g : w234091 p j} {i : ℕ} (hg : w666990.w231743 g i) {c : w921064 p}
    (hc : ∀ a, c.1 (w135277 a) = w135277 (g.1 a))
    {φ : w042895 p} (hφ : w910661 p i φ) : φ ∘ₗ c.1.symm.toLinearMap = φ := by
  have key : φ ∘ₗ c.1.toLinearMap = φ := Finsupp.lhom_ext fun l b => by
    show φ (c.1 (Finsupp.single l b)) = φ (Finsupp.single l b)
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul]
    congr 1
    rw [show c.1 (Finsupp.single l 1) = w135277 (g.1 (v663444 l)) by rw [← hc, w688438]]
    rcases lt_or_ge l i with hl | hl
    · rw [hφ l hl]
      exact w229394 hφ (Finsupp.support_mapRange.trans (hg.2 l hl))
    · rw [show (v663444 l : w617383 p j) = Finsupp.single l 1 from rfl, hg.1 l hl]
      exact congrArg φ (w688438 l)
  exact LinearMap.ext fun v => by simpa using (LinearMap.congr_fun key (c.1.symm v)).symm
def w028630 (j : ℕ) : OnePoint (ZMod p) → w617383 p j
  | OnePoint.infty => v663444 1
  | (s : ZMod p) => v663444 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • v663444 1
def w050773 (j : ℕ) : OnePoint (ZMod p) → w617383 p j
  | OnePoint.infty => v663444 0
  | (_ : ZMod p) => v663444 1
omit [Fact p.Prime] in
theorem w072521 (v : OnePoint (ZMod p)) : w864189 (w028630 j v) = w339665 (w864189 (v663444 0)) (w864189 (v663444 1)) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s =>
    show v489398 _ w509575 (v663444 0 + _ • v663444 1) = _
    rw [w964112, w246463]
    rfl
omit [Fact p.Prime] in
theorem w876780 (v : OnePoint (ZMod p)) :
    w864189 (w050773 j v) = w734374 (w864189 (v663444 0)) (w864189 (v663444 1)) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => rfl
theorem w197170 (v : OnePoint (ZMod p)) :
    w135277 (w028630 j v) = w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v := by
  induction v using OnePoint.rec with
  | infty => exact w688438 1
  | coe s =>
    show w135277 (v663444 0 + _ • v663444 1) = Finsupp.single 0 1 + s • Finsupp.single 1 1
    rw [w486378, w740991, w688438, w688438, w654768]
omit [Fact p.Prime] in
theorem w035451 (v : OnePoint (ZMod p)) :
    (w028630 j v).support ⊆ Finset.range 2 ∧ (w050773 j v).support ⊆ Finset.range 2 := by
  have h : ∀ a : w617383 p j, (∀ x, 2 ≤ x → a x = 0) → a.support ⊆ Finset.range 2 :=
    fun a h x hx => Finset.mem_range.2 (by_contra fun hx2 =>
      (Finsupp.mem_support_iff.1 hx) (h x (by omega)))
  have n0 : ∀ x, 2 ≤ x → (0 : ℕ) ≠ x ∧ (1 : ℕ) ≠ x := fun x hx => ⟨by omega, by omega⟩
  induction v using OnePoint.rec <;>
    exact ⟨h _ fun x hx => by simp [w028630, n0 x hx], h _ fun x hx => by simp [w050773, n0 x hx]⟩
theorem w463154 (v : OnePoint (ZMod p)) :
    ∃ g : w234091 p j, v099498 g 0 = w028630 j v ∧ v099498 g 1 = w050773 j v ∧
    Submodule.span (ZMod (p ^ (j + 1))) (v099498 g '' (({0, 1} : Finset ℕ) : Set ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (v099498 (1 : w234091 p j) '' (({0, 1} : Finset ℕ) : Set ℕ)) := by
  have indep : LinearIndependent (ZMod p) fun k => w135277 (![w028630 j v, w050773 j v] k) := by
    rw [show (fun k => w135277 (![w028630 j v, w050773 j v] k)) = ![w135277 (w028630 j v), w135277 (w050773 j v)]
      from funext fun k => by fin_cases k <;> rfl]
    induction v using OnePoint.rec with
    | infty => simpa [w028630, w050773, w688438] using w598981 (p := p) one_ne_zero
    | coe c =>
      rw [LinearIndependent.pair_iff, w197170 (j := j) (c : OnePoint (ZMod p))]
      intro s t hst
      have h0 := Finsupp.ext_iff.1 hst 0
      have h1 := Finsupp.ext_iff.1 hst 1
      simp [w990774, w050773, w688438] at h0 h1
      subst h0
      simpa using h1
  obtain ⟨g, hg⟩ := w911203 _ indep Fin.valEmbedding
  have w586492 : v099498 g 0 = w028630 j v := hg 0
  have g1 : v099498 g 1 = w050773 j v := hg 1
  refine ⟨g, w586492, g1, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    w586492, g1, w981806]
  induction v using OnePoint.rec with
  | infty => exact congrArg _ (Set.pair_comm _ _)
  | coe s =>
    show Submodule.span _ {v663444 0 + _ • v663444 1, v663444 1} = _
    apply le_antisymm <;>
      rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      refine ⟨Submodule.mem_span_pair.2 ?_, Submodule.subset_span (by simp)⟩
    · exact ⟨1, _, by rw [one_smul]⟩
    · exact ⟨1, -_, by rw [one_smul, neg_smul, add_neg_cancel_right]⟩
end w151609
end w357961.w534253.w357961.w080701
