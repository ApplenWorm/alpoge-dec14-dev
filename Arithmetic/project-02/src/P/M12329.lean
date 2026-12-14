module

public import P.M56929

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

namespace w151609

theorem w176721 : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem w903274 (n : ℕ) (hn : n < p) : w117678 p 0 ((n : ℕ) : ZMod (p ^ (j + 1))) = n := by
  have : n < p ^ (j + 1) := hn.trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [w117678, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one]

theorem w654768 (c : ZMod p) : w117678 p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  rw [w903274 _ (ZMod.val_lt c), ZMod.natCast_zmod_val]

theorem w688438 (l : ℕ) : w135277 (v663444 l : w617383 p j) = Finsupp.single l 1 := by
  have one : w117678 p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
    simpa using w903274 (j := j) 1 (Fact.out : p.Prime).one_lt
  rw [w135277, Finsupp.mapRange_single, one]

theorem w486378 (a b : w617383 p j) : w135277 (a + b) = w135277 a + w135277 b :=
  Finsupp.ext fun l => w142077 (a l) (b l)

theorem w740991 (c : ZMod (p ^ (j + 1))) (a : w617383 p j) : w135277 (c • a) = w117678 p 0 c • w135277 a :=
  Finsupp.ext fun l => w197875 c (a l)

theorem w447268 (d : v954643 p) : ∃ a : w617383 p j, w135277 a = d :=
  ⟨d.mapRange (fun c => ((c.val : ℕ) : ZMod (p ^ (j + 1)))) (by simp), Finsupp.ext fun l => w654768 (d l)⟩

theorem w841282 (g : w234091 p j) : ∃ c : w921064 p, ∀ a, c.1 (w135277 a) = w135277 (g.1 a) :=
  let ⟨b, _, hb, _⟩ := w045009 (p := p) (n := j)
  ⟨⟨(b g).1, (b g).2⟩, hb g⟩

omit [Fact p.Prime] in
theorem w981806 (l : ℕ) : v099498 (1 : w234091 p j) l = v663444 l := rfl

theorem w479567 (g : w234091 p j) (i : ℕ) : w135277 (v099498 g i) ≠ 0 := by
  obtain ⟨c, hc⟩ := w841282 g
  rw [← hc, w688438]
  simp

theorem w598981 {i i' : ℕ} (h : i ≠ i') :
    LinearIndependent (ZMod p) ![(Finsupp.single i 1 : v954643 p), Finsupp.single i' 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e₁ := DFunLike.congr_fun e i
  have e₂ := DFunLike.congr_fun e i'
  simp [h, h.symm] at e₁ e₂
  exact ⟨e₁, e₂⟩

theorem w185914 {i : ℕ} {a : w617383 p j} (ha : ¬ w509259 p i (w135277 a)) :
    ∃ g : w234091 p j, v099498 g i = a ∧ ∀ l < i, v099498 g l = v663444 l := by
  have ind : LinearIndependent (ZMod p) fun l : Fin (i + 1) =>
      w135277 ((Fin.snoc (fun l : Fin i => v663444 l) a : Fin (i + 1) → w617383 p j) l) := by
    have e := Fin.comp_snoc (w135277 : w617383 p j → v954643 p) (fun l : Fin i => v663444 l) a
    rw [← Function.comp_def w135277, e, linearIndependent_finSnoc]
    simp only [Function.comp_def, w688438]
    refine ⟨(Finsupp.basisSingleOne (R := ZMod p)).linearIndependent.comp Fin.val Fin.val_injective, fun h => ha ?_⟩
    have le : Submodule.span (ZMod p) (Set.range fun l : Fin i => (Finsupp.single l 1 : v954643 p)) ≤ w691908 p i := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact Finsupp.single_mem_supported _ _ (by simp)
    exact Finset.coe_subset.1 (le h)
  obtain ⟨g, hg⟩ := w911203 _ ind Fin.valEmbedding
  exact ⟨g, by simpa using hg (Fin.last i), fun l hl =>
    (hg (Fin.castSucc ⟨l, hl⟩)).trans (by rw [Fin.snoc_castSucc])⟩

theorem w065005 {d : v954643 p} : w509259 p 0 d ↔ d = 0 := by simp [w509259]

theorem w359419 {i : ℕ} {d : v954643 p} (h : ¬ w509259 p i d) : d ≠ 0 := by
  rintro rfl
  exact h (by simp [w509259])

theorem w080288 {a : w617383 p j} (ha : w135277 a ≠ 0) : ∃ g : w234091 p j, v099498 g 0 = a :=
  (w185914 (i := 0) (by rwa [w065005])).imp fun _ h => h.1

theorem w571722 {R : Type} [Zero R] (a : ℕ →₀ R) : ∀ᶠ n in atTop, a.support ⊆ Finset.range n :=
  (eventually_gt_atTop (a.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)

theorem w299170 {d : v954643 p} {n : ℕ} (h : d.support ⊆ Finset.range n) : Submodule.span (ZMod p) {d} ≤ w691908 p n := by
  rw [Submodule.span_singleton_le_iff_mem]
  exact Finset.coe_subset.2 h

theorem w186072 (d : v954643 p) : ∀ᶠ n in atTop, Submodule.span (ZMod p) {d} ≤ w691908 p n :=
  (w571722 d).mono fun _ => w299170

theorem w261796 {d : v954643 p} (hd : d ≠ 0) : ∃ φ : w042895 p, w736061 p φ ∧ φ d ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
  refine ⟨Finsupp.lapply i, ⟨fun e => hi ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩, hi⟩
  · exact DFunLike.congr_fun e d
  · simp [e, hn.ne']

theorem w823771 (i : ℕ) : w736061 p (Finsupp.lapply i) := by
  refine ⟨fun e => ?_, (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
  simpa using DFunLike.congr_fun e (Finsupp.single i 1)

theorem w736061.v142046 {φ : w042895 p} (hφ : w736061 p φ) :
    ∀ᶠ d in atTop, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 :=
  let ⟨n, hn⟩ := eventually_atTop.1 hφ.2
  (eventually_ge_atTop n).mono fun _ hd i hi => hn i (hd.trans hi)

theorem w575386 {g : w234091 p j} {i : ℕ} (hg : w666990.w231743 g i) {c : w921064 p} (hc : ∀ a, c.1 (w135277 a) = w135277 (g.1 a))
    {φ : w042895 p} (hφ : w910661 p i φ) : φ ∘ₗ c.1.symm.toLinearMap = φ := by
  have w684590 : ∀ d : v954643 p, d.support ⊆ Finset.range i → φ d = 0 := fun d hd => by
    rw [← d.sum_single, map_finsuppSum]
    refine Finset.sum_eq_zero fun l hl => ?_
    beta_reduce
    rw [← Finsupp.smul_single_one, φ.map_smul, hφ l (Finset.mem_range.1 (hd hl)), smul_eq_mul, mul_zero]
  have e : φ ∘ₗ c.1.toLinearMap = φ := by
    refine Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_
    change φ (c.1 (Finsupp.single l 1)) = φ (Finsupp.single l 1)
    rw [← w688438 (j := j), hc]
    rcases lt_or_ge l i with hl | hl
    · rw [w684590 (w135277 (v099498 g l)) (Finsupp.support_mapRange.trans (hg.2 l hl)), w688438, hφ l hl]
    · rw [hg.1 l hl]
  refine LinearMap.ext fun d => ?_
  simpa using (DFunLike.congr_fun e (c.1.symm d)).symm

def w028630 (j : ℕ) : OnePoint (ZMod p) → w617383 p j
  | OnePoint.infty => v663444 1
  | (s : ZMod p) => v663444 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • v663444 1
def w050773 (j : ℕ) : OnePoint (ZMod p) → w617383 p j
  | OnePoint.infty => v663444 0
  | (_ : ZMod p) => v663444 1

omit [Fact p.Prime] in
theorem w072521 (v : OnePoint (ZMod p)) : w864189 (w028630 j v) = w339665 (w864189 (v663444 0)) (w864189 (v663444 1)) v := by
  cases v with
  | infty => rfl
  | coe s => exact (w964112 w509575 _ _).trans (by rw [w246463]; rfl)

omit [Fact p.Prime] in
theorem w876780 (v : OnePoint (ZMod p)) : w864189 (w050773 j v) = w734374 (w864189 (v663444 0)) (w864189 (v663444 1)) v := by
  cases v <;> rfl

theorem w197170 (v : OnePoint (ZMod p)) :
    w135277 (w028630 j v) = w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v := by
  cases v with
  | infty => exact w688438 1
  | coe s => exact (w486378 _ _).trans (by rw [w740991, w654768, w688438, w688438]; rfl)

omit [Fact p.Prime] in
theorem w035451 (v : OnePoint (ZMod p)) :
    (w028630 j v).support ⊆ Finset.range 2 ∧ (w050773 j v).support ⊆ Finset.range 2 := by
  have s : ∀ l < 2, (v663444 l : w617383 p j).support ⊆ Finset.range 2 := fun l hl =>
    Finsupp.support_single_subset.trans (by simpa using hl)
  cases v with
  | infty => exact ⟨s 1 one_lt_two, s 0 two_pos⟩
  | coe c =>
    exact ⟨Finsupp.support_add.trans (Finset.union_subset (s 0 two_pos) (Finsupp.support_smul.trans (s 1 one_lt_two))),
      s 1 one_lt_two⟩

theorem w463154 (v : OnePoint (ZMod p)) : ∃ g : w234091 p j, v099498 g 0 = w028630 j v ∧ v099498 g 1 = w050773 j v ∧
    Submodule.span (ZMod (p ^ (j + 1))) (v099498 g '' (({0, 1} : Finset ℕ) : Set ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (v099498 (1 : w234091 p j) '' (({0, 1} : Finset ℕ) : Set ℕ)) := by
  have ind : LinearIndependent (ZMod p) fun l : Fin 2 => w135277 ((![w028630 j v, w050773 j v] : Fin 2 → w617383 p j) l) := by
    have e : (fun l : Fin 2 => w135277 ((![w028630 j v, w050773 j v] : Fin 2 → w617383 p j) l)) =
        ![w135277 (w028630 j v), w135277 (w050773 j v)] := by
      ext1 l; fin_cases l <;> rfl
    rw [e, w197170]
    cases v with
    | infty => simpa [w990774, w050773, w688438] using w598981 (p := p) (one_ne_zero (α := ℕ))
    | coe s =>
      rw [LinearIndependent.pair_iff]
      intro a b e
      have e₁ := DFunLike.congr_fun e 0
      have e₂ := DFunLike.congr_fun e 1
      simp [w990774, w050773, w688438] at e₁ e₂
      exact ⟨e₁, by simpa [e₁] using e₂⟩
  obtain ⟨g, hg⟩ := w911203 _ ind Fin.valEmbedding
  have h₀ : v099498 g 0 = w028630 j v := hg 0
  have h₁ : v099498 g 1 = w050773 j v := hg 1
  refine ⟨g, h₀, h₁, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_pair, h₀, h₁, w981806]
  cases v with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    refine Submodule.ext fun x => ?_
    simp only [Submodule.mem_span_pair, w028630, w050773]
    constructor <;> rintro ⟨a, b, rfl⟩
    · exact ⟨a, a * s.val + b, by module⟩
    · exact ⟨a, b - a * s.val, by module⟩

end w151609

end w357961.w080701
