import Mathlib
import P.M98769

namespace v648205

namespace w507089

namespace w413431

variable {A : Type*} [AddCommGroup A]

private theorem w493782 {Q : Type*} [AddCommGroup Q] (K R : AddSubgroup A)
    (φ : K →+ Q) (hs : Function.Surjective φ) (hk : ∀ x : K, φ x = 0 ↔ (x : A) ∈ R) :
    Nonempty ((K ⧸ R.addSubgroupOf K) ≃+ Q) := by
  have h : R.addSubgroupOf K = φ.ker := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, hk]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq h).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hs)⟩

private theorem w025108 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (w843171 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = w843171 (e a)) (i : ℕ) (a : A) :
    e ((σA ^ i) a) = (w843171 ^ i) (e a) := by
  induction i generalizing a with
  | zero => simp only [pow_zero, AddMonoid.End.one_apply]
  | succ i ih =>
    rw [pow_succ, pow_succ]
    change e ((σA ^ i) (σA a)) = (w843171 ^ i) (w843171 (e a))
    rw [ih, he]

private theorem w164751 {C : Type*} [AddCommGroup C] (τ : AddMonoid.End C) (n : ℕ) (c : C) :
    w917488 τ n c = ∑ i ∈ Finset.range n, (τ ^ i) c :=
  AddMonoidHom.finsetSum_apply _ _ _

private theorem w366284 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (w843171 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = w843171 (e a)) (n : ℕ) (a : A) :
    e (w917488 σA n a) = w917488 w843171 n (e a) := by
  rw [w164751, w164751, map_sum]
  exact Finset.sum_congr rfl fun i _ => w025108 σA w843171 e he i a

private theorem w554363 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (w843171 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = w843171 (e a)) (a : A) :
    e ((1 - σA) a) = (1 - w843171) (e a) := by
  change e (a - σA a) = e a - w843171 (e a)
  rw [map_sub, he]

private theorem w887703 {B : Type*} [AddCommGroup B] (f g : AddMonoid.End A)
    (f' g' : AddMonoid.End B) (e : A ≃+ B) (hf : ∀ a, e (f a) = f' (e a))
    (hg : ∀ a, e (g a) = g' (e a)) :
    Nonempty ((f.ker ⧸ g.range.addSubgroupOf f.ker) ≃+
      (f'.ker ⧸ g'.range.addSubgroupOf f'.ker)) := by
  have hmem : ∀ x : f.ker, e x ∈ f'.ker := fun x => by
    show f' (e x) = 0
    rw [← hf, show f x = 0 from x.2, map_zero]
  let ψ : f.ker →+ f'.ker :=
    AddMonoidHom.codRestrict ((e : A →+ B).comp f.ker.subtype) f'.ker hmem
  refine w493782 f.ker g.range ((QuotientAddGroup.mk' _).comp ψ) ?_ ?_
  · intro q
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      have hy : e.symm y ∈ f.ker := by
        show f (e.symm y) = 0
        apply e.injective
        rw [hf, e.apply_symm_apply, map_zero]
        exact y.2
      exact ⟨⟨e.symm y, hy⟩,
        congrArg (QuotientAddGroup.mk' _) (Subtype.ext (e.apply_symm_apply (y : B)))⟩
  · intro x
    change (QuotientAddGroup.mk (ψ x) : f'.ker ⧸ g'.range.addSubgroupOf f'.ker) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    change (∃ b, g' b = e x) ↔ ∃ a, g a = (x : A)
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨e.symm b, e.injective (by rw [hg, e.apply_symm_apply, hb])⟩
    · rintro ⟨a, ha⟩
      exact ⟨e a, by rw [← hg, ha]⟩

private theorem w924455 {B : Type*} [AddCommGroup B] (f1 g1 : AddMonoid.End A)
    (f2 g2 : AddMonoid.End B) (f g : AddMonoid.End (A × B)) (hf : ∀ x, f x = (f1 x.1, f2 x.2))
    (hg : ∀ x, g x = (g1 x.1, g2 x.2)) :
    Nonempty ((f.ker ⧸ g.range.addSubgroupOf f.ker) ≃+
      (f1.ker ⧸ g1.range.addSubgroupOf f1.ker) × (f2.ker ⧸ g2.range.addSubgroupOf f2.ker)) := by
  have h1 : ∀ x : f.ker, (x : A × B).1 ∈ f1.ker := fun x => by
    show f1 (x : A × B).1 = 0
    exact congrArg Prod.fst ((hf x).symm.trans (show f x = 0 from x.2))
  have h2 : ∀ x : f.ker, (x : A × B).2 ∈ f2.ker := fun x => by
    show f2 (x : A × B).2 = 0
    exact congrArg Prod.snd ((hf x).symm.trans (show f x = 0 from x.2))
  let w997924 : f.ker →+ f1.ker :=
    AddMonoidHom.codRestrict ((AddMonoidHom.fst A B).comp f.ker.subtype) f1.ker h1
  let w693812 : f.ker →+ f2.ker :=
    AddMonoidHom.codRestrict ((AddMonoidHom.snd A B).comp f.ker.subtype) f2.ker h2
  refine w493782 f.ker g.range
    (((QuotientAddGroup.mk' _).comp w997924).prod ((QuotientAddGroup.mk' _).comp w693812)) ?_ ?_
  · rintro ⟨w087246, w105579⟩
    induction w087246 using QuotientAddGroup.induction_on with
    | H w223984 =>
      induction w105579 using QuotientAddGroup.induction_on with
      | H y2 =>
        have hy : ((w223984 : A), (y2 : B)) ∈ f.ker := by
          show f ((w223984 : A), (y2 : B)) = 0
          rw [hf]
          exact Prod.ext (show f1 w223984 = 0 from w223984.2) (show f2 y2 = 0 from y2.2)
        exact ⟨⟨_, hy⟩, rfl⟩
  · intro x
    change ((QuotientAddGroup.mk (w997924 x) : f1.ker ⧸ g1.range.addSubgroupOf f1.ker),
      (QuotientAddGroup.mk (w693812 x) : f2.ker ⧸ g2.range.addSubgroupOf f2.ker)) = 0 ↔ _
    rw [Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
    change ((∃ a, g1 a = (x : A × B).1) ∧ ∃ b, g2 b = (x : A × B).2) ↔
      ∃ c, g c = (x : A × B)
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨(a, b), by rw [hg]; exact Prod.ext ha hb⟩
    · rintro ⟨⟨a, b⟩, h⟩
      rw [hg] at h
      exact ⟨⟨a, congrArg Prod.fst h⟩, ⟨b, congrArg Prod.snd h⟩⟩

theorem w479742 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A) (w843171 : AddMonoid.End B)
    (σ : AddMonoid.End (A × B)) (hσ : ∀ x, σ x = (σA x.1, w843171 x.2)) (n : ℕ) :
    Nonempty (v019152 σ n ≃+ v019152 σA n × v019152 w843171 n) ∧ Nonempty (w881043 σ n ≃+ w881043 σA n × w881043 w843171 n) := by
  have h1 : ∀ x, (AddMonoidHom.fst A B) (σ x) = σA ((AddMonoidHom.fst A B) x) :=
    fun x => congrArg Prod.fst (hσ x)
  have h2 : ∀ x, (AddMonoidHom.snd A B) (σ x) = w843171 ((AddMonoidHom.snd A B) x) :=
    fun x => congrArg Prod.snd (hσ x)
  have hN : ∀ x, w917488 σ n x = (w917488 σA n x.1, w917488 w843171 n x.2) := fun x =>
    Prod.ext (w366284 σ σA (AddMonoidHom.fst A B) h1 n x)
      (w366284 σ w843171 (AddMonoidHom.snd A B) h2 n x)
  have hS : ∀ x, (1 - σ) x = ((1 - σA) x.1, (1 - w843171) x.2) := fun x =>
    Prod.ext (w554363 σ σA (AddMonoidHom.fst A B) h1 x)
      (w554363 σ w843171 (AddMonoidHom.snd A B) h2 x)
  exact ⟨w924455 (1 - σA) (w917488 σA n) (1 - w843171) (w917488 w843171 n) (1 - σ) (w917488 σ n) hS hN,
    w924455 (w917488 σA n) (1 - σA) (w917488 w843171 n) (1 - w843171) (w917488 σ n) (1 - σ) hN hS⟩

theorem w130122 {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A) (w843171 : AddMonoid.End B)
    (n : ℕ) (e : A ≃+ B) (he : ∀ a, e (σA a) = w843171 (e a)) :
    Nonempty (v019152 σA n ≃+ v019152 w843171 n) ∧ Nonempty (w881043 σA n ≃+ w881043 w843171 n) := by
  have hN : ∀ a, e (w917488 σA n a) = w917488 w843171 n (e a) :=
    w366284 σA w843171 e.toAddMonoidHom he n
  have hS : ∀ a, e ((1 - σA) a) = (1 - w843171) (e a) :=
    w554363 σA w843171 e.toAddMonoidHom he
  exact ⟨w887703 (1 - σA) (w917488 σA n) (1 - w843171) (w917488 w843171 n) e hS hN,
    w887703 (w917488 σA n) (1 - σA) (w917488 w843171 n) (1 - w843171) e hN hS⟩

end w413431

end w507089

end v648205
