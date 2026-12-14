import Mathlib
import R.M88175
import R.M83289
import R.M82008
import R.M70167
import R.M25312

namespace w947660
namespace w165449

section Lattice

variable (k : Type*) [CommRing k] (ι : Type*)
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]

theorem w532531 {κ : Sort*} (h : ι) (F : κ → Ideal S) :
    w689693 k ι S h (⨆ j, F j) ≤ ⨆ j, w689693 k ι S h (F j) := by
  refine w786308 k ι S h (iSup_mono fun j => w243580 k ι S h (F j)) ?_
  intro g hg
  refine Submodule.iSup_induction (motive := fun x =>
      w175951 k ι S h x ∈ ⨆ j, w689693 k ι S h (F j)) (fun j => F j) hg ?_ ?_ ?_
  · intro j x hx
    exact le_iSup (fun j => w689693 k ι S h (F j)) j
      (w130816 k ι S h (F j) hx)
  · simp only [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    simp only [map_add]
    exact Submodule.add_mem _ hx hy

theorem w832283 (h : ι) (n : ℕ) (F : ℕ → Ideal S) :
    w689693 k ι S h (⨆ i, ⨆ _ : i ≤ n, F i) ≤
      ⨆ i, ⨆ _ : i ≤ n, w689693 k ι S h (F i) :=
  (w532531 k ι S h (fun i => ⨆ _ : i ≤ n, F i)).trans
    (iSup_mono fun i => w532531 k ι S h (fun _ : i ≤ n => F i))

end Lattice

section w289150

variable (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S₁ : Type*) [CommRing S₁] [Algebra k S₁] [Algebra (MvPolynomial ι k) S₁]
  [IsScalarTower k (MvPolynomial ι k) S₁] [Algebra.FormallyEtale (MvPolynomial ι k) S₁]
  (φ : S →ₐ[k] S₁) (T : Finset ι) (s h : ι)

theorem w898328
    (w577744 : s ∈ T)
    (w660186 : ∀ i ∈ T, i ≠ s → φ (v724479 k ι S i) = v724479 k ι S₁ i * v724479 k ι S₁ s)
    (hs : φ (v724479 k ι S s) = v724479 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (v724479 k ι S i) = v724479 k ι S₁ i)
    (hnzd : v724479 k ι S₁ s ∈ nonZeroDivisors S₁)
    (w646872 : h ∈ T) (w136683 : h ≠ s)
    (J : Ideal S) (L : ℕ → Ideal S₁) (m : ℕ)
    (hL : ∀ i ≤ m,
      Ideal.span {v724479 k ι S₁ s ^ (m - i)} * L i = Ideal.map φ (w307510 k i J))
    (i : ℕ) (hi : i < m) :
    w689693 k ι S₁ h (L i) ≤ L i ⊔ L (i + 1) := by
  refine w786308 k ι S₁ h le_sup_left ?_
  intro g hg
  have hc : m - i = (m - i - 1) + 1 := by omega
  have w513829 : Ideal.span {v724479 k ι S₁ s ^ ((m - i - 1) + 1)} * L i
      = Ideal.map φ (w307510 k i J) := by
    rw [← hc]
    exact hL i (le_of_lt hi)
  have hD : Ideal.map φ (w516337 k (w307510 k i J)) ≤
      Ideal.span {v724479 k ι S₁ s ^ (m - i - 1)} * L (i + 1) := by
    have h2 := hL (i + 1) (by omega)
    have h3 : m - (i + 1) = m - i - 1 := by omega
    rw [h3] at h2
    rw [← w280806]
    exact le_of_eq h2.symm
  exact w638673 k ι S S₁ φ T s w660186 hs hout hnzd h w646872 w136683
    (w307510 k i J) (L i) (L (i + 1)) (m - i - 1) w513829 hD g hg

theorem w873253
    (w941848 : s ∈ T)
    (w660186 : ∀ i ∈ T, i ≠ s → φ (v724479 k ι S i) = v724479 k ι S₁ i * v724479 k ι S₁ s)
    (hs : φ (v724479 k ι S s) = v724479 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (v724479 k ι S i) = v724479 k ι S₁ i)
    (hnzd : v724479 k ι S₁ s ∈ nonZeroDivisors S₁)
    (w646872 : h ∈ T) (w136683 : h ≠ s)
    (J : Ideal S) (L : ℕ → Ideal S₁) (m : ℕ)
    (hL : ∀ i ≤ m,
      Ideal.span {v724479 k ι S₁ s ^ (m - i)} * L i = Ideal.map φ (w307510 k i J))
    (l : ℕ) (hl : l ≤ m) :
    w939437 k ι S₁ h l (L 0) ≤ ⨆ i, ⨆ _ : i ≤ l, L i := by
  revert hl
  induction l with
  | zero =>
      intro _
      rw [w010076]
      exact le_iSup₂ (f := fun i (_ : i ≤ 0) => L i) 0 le_rfl
  | succ l ih =>
      intro hl
      rw [w446156]
      have hlm : l ≤ m := Nat.le_of_succ_le hl
      have h1 := ih hlm
      refine le_trans (w089766 k ι S₁ h h1) ?_
      refine le_trans (w832283 k ι S₁ h l L) ?_
      refine iSup_le fun i => iSup_le fun hi => ?_
      have w588651 : i < m := lt_of_le_of_lt hi (by omega)
      have w424931 := w898328 k ι S S₁ φ T s h
        w941848 w660186 hs hout hnzd w646872 w136683 J L m hL i w588651
      refine w424931.trans (sup_le ?_ ?_)
      · exact le_iSup₂ (f := fun j (_ : j ≤ l + 1) => L j) i (by omega)
      · exact le_iSup₂ (f := fun j (_ : j ≤ l + 1) => L j) (i + 1) (by omega)

theorem w346010 [Fintype ι]
    (w941848 : s ∈ T)
    (w660186 : ∀ i ∈ T, i ≠ s → φ (v724479 k ι S i) = v724479 k ι S₁ i * v724479 k ι S₁ s)
    (hs : φ (v724479 k ι S s) = v724479 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (v724479 k ι S i) = v724479 k ι S₁ i)
    (hnzd : v724479 k ι S₁ s ∈ nonZeroDivisors S₁)
    (w646872 : h ∈ T) (w136683 : h ≠ s)
    (J : Ideal S) (L : ℕ → Ideal S₁) (m : ℕ)
    (hL : ∀ i ≤ m,
      Ideal.span {v724479 k ι S₁ s ^ (m - i)} * L i = Ideal.map φ (w307510 k i J))
    (n : ℕ) (hn : n ≤ m) :
    w307510 k n (L 0) ≤
      ⨆ i, ⨆ _ : i ≤ n,
        w191813 k (Ideal.span ({v724479 k ι S₁ h} : Set S₁)) (n - i) (L i) := by
  refine (w866218 k ι S₁ h n (L 0)).trans ?_
  refine iSup_le fun l => iSup_le fun hln => ?_
  have hlm : l ≤ m := hln.trans hn
  have h1 : w939437 k ι S₁ h l (L 0) ≤ ⨆ i, ⨆ _ : i ≤ l, L i :=
    w873253 k ι S S₁ φ T s h
      w941848 w660186 hs hout hnzd w646872 w136683 J L m hL l hlm
  refine (w691748 k (Ideal.span ({v724479 k ι S₁ h} : Set S₁)) (n - l) h1).trans ?_
  refine (w453122 k (Ideal.span ({v724479 k ι S₁ h} : Set S₁)) (n - l)
    (fun i => ⨆ _ : i ≤ l, L i)).trans ?_
  refine iSup_le fun i => ?_
  refine (w453122 k (Ideal.span ({v724479 k ι S₁ h} : Set S₁)) (n - l)
    (fun _ : i ≤ l => L i)).trans ?_
  refine iSup_le fun hi => ?_
  have h2 : w191813 k (Ideal.span ({v724479 k ι S₁ h} : Set S₁)) (n - l) (L i) ≤
      w191813 k (Ideal.span ({v724479 k ι S₁ h} : Set S₁)) (n - i) (L i) :=
    w402229 k (Ideal.span ({v724479 k ι S₁ h} : Set S₁))
      (by omega : n - l ≤ n - i) (L i)
  exact h2.trans (le_iSup₂
    (f := fun j (_ : j ≤ n) =>
      w191813 k (Ideal.span ({v724479 k ι S₁ h} : Set S₁)) (n - j) (L j))
    i (hi.trans hln))

end w289150

end w165449
end w947660
