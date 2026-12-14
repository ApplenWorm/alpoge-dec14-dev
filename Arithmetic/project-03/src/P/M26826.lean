module
public import P.M46938

@[expose] public section

noncomputable section
namespace w387988.w898504
open Finset IsDedekindDomain NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma w220177 {q : HeightOneSpectrum (𝓞 K)} {n : ℤ} {x y z : K} (hxz : x ≠ z)
    (h₁ : n ≤ v121985 q (x - y)) (h₂ : n ≤ v121985 q (y - z)) : n ≤ v121985 q (x - z) := by
  by_cases hxy : x - y = 0
  · rwa [sub_eq_zero.1 hxy]
  by_cases hyz : y - z = 0
  · rwa [← sub_eq_zero.1 hyz]
  have w252570 : x - z ≠ 0 := sub_ne_zero.2 hxz
  have w573381 : ∀ t : K, t ≠ 0 → q.valuation K t ≠ 0 := fun t ht => (Valuation.ne_zero_iff _).2 ht
  have hsum : x - z = (x - y) + (y - z) := by ring
  have hle := (q.valuation K).map_add (x - y) (y - z)
  rw [← hsum] at hle
  unfold v121985 at h₁ h₂ ⊢
  rcases le_max_iff.1 hle with h | h
  · have := (WithZero.log_le_log (w573381 _ w252570) (w573381 _ hxy)).2 h
    omega
  · have := (WithZero.log_le_log (w573381 _ w252570) (w573381 _ hyz)).2 h
    omega

private lemma w003736 {P : Finset (HeightOneSpectrum (𝓞 K))} {n : HeightOneSpectrum (𝓞 K) → ℤ} {x x' : K}
    (h : ∀ q, n q ≤ v121985 q (x - x') ∧ n q ≤ v121985 q (x' - x)) (q : HeightOneSpectrum (𝓞 K)) :
    v711957 P n x q ⊆ v711957 P n x' q := by
  unfold v711957
  split_ifs
  · rintro y (rfl | hy)
    · exact Or.inr (h q).1
    · by_cases hyx : y = x'
      · exact Or.inl hyx
      · exact Or.inr (w220177 hyx hy (h q).1)
  · exact subset_rfl

private lemma w194102 {P : Finset (HeightOneSpectrum (𝓞 K))} {n : HeightOneSpectrum (𝓞 K) → ℤ}
    {x x' : K} (h : ∀ q, n q ≤ v121985 q (x - x') ∧ n q ≤ v121985 q (x' - x)) : v711957 P n x = v711957 P n x' :=
  funext fun q => (w003736 h q).antisymm (w003736 (fun q => (h q).symm) q)

private lemma w353782 (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) {a a' : K} (ha : a ∈ A)
    (ha' : a' ∈ A) :
    v711957 P (fun q => -∑ p ∈ A ×ˢ A, |v121985 q (p.1 - p.2)|) a =
      v711957 P (fun q => -∑ p ∈ A ×ˢ A, |v121985 q (p.1 - p.2)|) a' := by
  refine w194102 fun q => ?_
  have key : ∀ p ∈ A ×ˢ A, -∑ p ∈ A ×ˢ A, |v121985 q (p.1 - p.2)| ≤ v121985 q (p.1 - p.2) := fun p hp =>
    (neg_le_neg (single_le_sum (f := fun p : K × K => |v121985 q (p.1 - p.2)|) (fun _ _ => abs_nonneg _) hp)).trans
      (neg_abs_le _)
  exact ⟨key (a, a') (mem_product.2 ⟨ha, ha'⟩), key (a', a) (mem_product.2 ⟨ha', ha⟩)⟩

private lemma w333604 (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K) (hA : A.Nonempty)
    (n₀ : HeightOneSpectrum (𝓞 K) → ℤ) (w858191 : Setoid K) : (v750023.v317341 A n₀ w858191).v225906 P A C :=
  ⟨subset_rfl, hA, fun _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ _ _ h => h,
    fun _ _ _ _ c _ _ => w858191.iseqv.refl c⟩

theorem w231628 : w006004 := by
  intro w768056 w301437 w395855 η κ R₀ K _ _ P A B C N w858191 hη w387727 hκ w690720 hR₀ hA hB hC w671926 w819175 hAN hBN w226095 hP _
    w594416 w587115 hstart hAB hAC
  obtain ⟨L, hL, hdisj, hcover, w351366⟩ := w301437 w768056 (η / 70) κ R₀ K P A B C
    (v750023.v317341 A (fun q => -∑ p ∈ A ×ˢ A, |v121985 q (p.1 - p.2)|) w858191) (by positivity) hκ w690720 hB hC hP
    (w333604 P A C hA _ w858191)
  by_contra hno
  push Not at hno
  exact w395855 w768056 η κ R₀ K P A B C N _ w858191 L hη w387727 hκ w690720 hR₀ hA hB hC w671926 w819175 hAN hBN w226095 w594416 w587115
    hstart hAB hAC (fun a ha a' ha' => w353782 P A ha ha')
    (fun τ hτ => ⟨(hL τ hτ).1, (hL τ hτ).2.2.2.1, ((hL τ hτ).2.2.2.2.2).resolve_left (hno τ (hL τ hτ).2.2.2.1)⟩)
    hdisj hcover w351366

end w387988.w898504
