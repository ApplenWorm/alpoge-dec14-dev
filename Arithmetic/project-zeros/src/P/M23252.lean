import Mathlib
import P.M33870
import P.M96595
import P.M51919
import P.M98769

namespace v648205

namespace w507089

namespace w836705

namespace v502187

open NumberField NumberField.InfinitePlace w413431

private theorem w416191 {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    (α β : ∀ i, A i →+ A i) (α' β' : (∀ i, A i) →+ (∀ i, A i))
    (hα : ∀ f i, α' f i = α i (f i)) (hβ : ∀ f i, β' f i = β i (f i)) :
    Nonempty ((α'.ker ⧸ β'.range.addSubgroupOf α'.ker) ≃+
      ∀ i, ((α i).ker ⧸ (β i).range.addSubgroupOf (α i).ker)) := by
  classical
  let r : ∀ i, α'.ker →+ (α i).ker := fun i =>
    AddMonoidHom.mk' (fun x => ⟨x.1 i, by
      rw [AddMonoidHom.mem_ker, ← hα]; exact congrFun (AddMonoidHom.mem_ker.mp x.2) i⟩)
      (fun x y => rfl)
  let φ : α'.ker →+ ∀ i, ((α i).ker ⧸ (β i).range.addSubgroupOf (α i).ker) :=
    AddMonoidHom.pi (fun i => (QuotientAddGroup.mk' _).comp (r i))
  have hsurj : Function.Surjective φ := by
    intro q
    choose y hy using fun i => QuotientAddGroup.mk_surjective (q i)
    refine ⟨⟨fun i => (y i).1, ?_⟩, ?_⟩
    · rw [AddMonoidHom.mem_ker]
      funext i
      rw [hα]
      exact AddMonoidHom.mem_ker.mp (y i).2
    · funext i
      exact hy i
  have w441061 : φ.ker = β'.range.addSubgroupOf α'.ker := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
    constructor
    · intro h
      have hx : ∀ i, ∃ g, β i g = x.1 i := by
        intro i
        have h1 := congrFun h i
        change (QuotientAddGroup.mk (r i x) : (α i).ker ⧸ (β i).range.addSubgroupOf (α i).ker) = 0
          at h1
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
          AddMonoidHom.mem_range] at h1
        exact h1
      choose g hg using hx
      exact ⟨g, funext fun i => by rw [hβ, hg]⟩
    · rintro ⟨g, hg⟩
      funext i
      change (QuotientAddGroup.mk (r i x) : (α i).ker ⧸ (β i).range.addSubgroupOf (α i).ker) = 0
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
      exact ⟨g i, by rw [← hβ, hg]; rfl⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq w441061.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)⟩

theorem w503660 {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    (σ : ∀ i, AddMonoid.End (A i)) (τ : AddMonoid.End (∀ i, A i)) (hτ : ∀ f i, τ f i = σ i (f i))
    (n : ℕ) (hfin : ∀ i, w878995 (σ i) n) : w878995 τ n ∧ w020314 τ n = ∏ i, w020314 (σ i) n := by
  classical
  have w462571 : ∀ (k : ℕ) (f : ∀ i, A i) (i : ι), (τ ^ k) f i = (σ i ^ k) (f i) := by
    intro k
    induction k with
    | zero => intro f i; rfl
    | succ k ih =>
      intro f i
      rw [pow_succ, pow_succ]
      show (τ ^ k) (τ f) i = (σ i ^ k) (σ i (f i))
      rw [ih, hτ]
  have hsum : ∀ (m : ℕ) (f : ∀ i, A i) (i : ι),
      (∑ k ∈ Finset.range m, τ ^ k) f i = (∑ k ∈ Finset.range m, σ i ^ k) (f i) := by
    intro m
    induction m with
    | zero => intro f i; rfl
    | succ m ih =>
      intro f i
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      change (∑ k ∈ Finset.range m, τ ^ k) f i + (τ ^ m) f i =
        (∑ k ∈ Finset.range m, σ i ^ k) (f i) + (σ i ^ m) (f i)
      rw [ih, w462571]
  have hnorm : ∀ (f : ∀ i, A i) (i : ι), w917488 τ n f i = w917488 (σ i) n (f i) :=
    hsum n
  have hsub : ∀ (f : ∀ i, A i) (i : ι), (1 - τ) f i = (1 - σ i) (f i) := by
    intro f i
    change f i - τ f i = f i - σ i (f i)
    rw [hτ]
  obtain ⟨e0⟩ := w416191 (fun i => (1 - σ i : AddMonoid.End (A i)))
    (fun i => w917488 (σ i) n) (1 - τ : AddMonoid.End (∀ i, A i)) (w917488 τ n) hsub hnorm
  obtain ⟨e1⟩ := w416191 (fun i => w917488 (σ i) n)
    (fun i => (1 - σ i : AddMonoid.End (A i))) (w917488 τ n) (1 - τ : AddMonoid.End (∀ i, A i))
    hnorm hsub
  have w235375 : v019152 τ n ≃+ ∀ i, v019152 (σ i) n := e0
  have w791086 : w881043 τ n ≃+ ∀ i, w881043 (σ i) n := e1
  have : ∀ i, Finite (v019152 (σ i) n) := fun i => (hfin i).1
  have : ∀ i, Finite (w881043 (σ i) n) := fun i => (hfin i).2
  refine ⟨⟨Finite.of_equiv _ w235375.symm.toEquiv, Finite.of_equiv _ w791086.symm.toEquiv⟩, ?_⟩
  unfold w020314
  rw [Nat.card_congr w235375.toEquiv, Nat.card_congr w791086.toEquiv, Nat.card_pi, Nat.card_pi]
  push_cast
  rw [Finset.prod_div_distrib]

end v502187

end w836705

end w507089

end v648205
