module
public import P.M70871
public import P.M18644
public import P.M50049
public import P.M87564
public import P.M26091
public import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w435966

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w329984 {R : Type} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    w047857.w786356 s (w047857.w786356 (-s) Z) = Z := by
  unfold w047857.w786356
  rw [Matrix.mulVec_mulVec, w047857.w700195, add_neg_cancel, w047857.w582252, Matrix.one_mulVec]

private theorem w326514 {R : Type} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    w047857.w786356 (-s) (w047857.w786356 s Z) = Z := by
  unfold w047857.w786356
  rw [Matrix.mulVec_mulVec, w047857.w700195, neg_add_cancel, w047857.w582252, Matrix.one_mulVec]

private def w945849 {ν Λ R : Type} [CommRing R] {r : ℕ} (s : Λ → R) (h : (Fin (r + 1) × ν) × Λ → R) :
    ((Fin (r + 1) × ν) × Λ → R) ≃ ((ν × Fin (r + 1)) × Λ → R) where
  toFun f y := w047857.w786356 (-s y.2) (fun i => f ((i, y.1.1), y.2) + h ((i, y.1.1), y.2)) y.1.2
  invFun g x := w047857.w786356 (s x.2) (fun k => g ((x.1.2, k), x.2)) x.1.1 - h x
  left_inv f := by
    funext x
    obtain ⟨⟨i, j⟩, τ⟩ := x
    show w047857.w786356 (s τ) (w047857.w786356 (-s τ) (fun i => f ((i, j), τ) + h ((i, j), τ))) i - h ((i, j), τ) =
      f ((i, j), τ)
    rw [w329984]
    ring
  right_inv g := by
    funext y
    obtain ⟨⟨j, k⟩, τ⟩ := y
    show w047857.w786356 (-s τ) (fun i => (w047857.w786356 (s τ) (fun k => g ((j, k), τ)) i - h ((i, j), τ)) + h ((i, j), τ)) k =
      g ((j, k), τ)
    simp only [sub_add_cancel]
    rw [w326514]

private theorem w775159 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B :=
  measureReal_mono fun o ho => h o ho

private theorem w891172 (A B : w131897 → Prop) : v780494 (fun o => A o ∨ B o) ≤ v780494 A + v780494 B :=
  measureReal_union_le _ _

private theorem w820180 {ι : Type} [Fintype ι] (A : ι → w131897 → Prop) :
    v780494 (fun o => ∃ i, A i o) ≤ ∑ i, v780494 (A i) := by
  unfold v780494
  have hU : {o | ∃ i, A i o} = ⋃ i, {o | A i o} := by
    ext o
    simp
  rw [hU]
  exact measureReal_iUnion_fintype_le _


open Classical in
theorem w652448 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {ν : Type} [Fintype ν]
    [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m] (ϖ : 𝓞 L) (X : Fin (r + 1) × ν → w131897 → w778835 w.D q₁)
    (T : w131897 → Fin (r + 1) × ν → w778835 w.D m) (Z : ν × Fin (r + 1) → w131897 → w778835 w.D (q₁ * m))
    (c : (Fin (r + 1) × ν → w778835 w.D m) → Fin (r + 1) × ν → 𝓞 L) {ε₁ ε₂ : ℝ}
    (w512847 : v780494 (fun o => ∃ x : Fin (r + 1) × ν,
               ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * w.w623945 1 (Z (x.2, l)) o ≠
                 w.w623945 1 (X x) o + (q₁ : 𝓞 L) * w136914 (w.v072991 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x) ≤ ε₂)
    (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n))
    (hF : w.w356504 P n ε₁ F fun x => w.w623945 1 (X x)) (w601808 : w369767 (v908891 (fun o i => F i o) T)) :
    w.w356504 P n (ε₂ + (r + 1) * ε₁)
      (fun y o => w047857.w786356 (-w.w293067 P n (y.2 • ϖ)) (fun i => F ((i, y.1.1), y.2) o +
        w.w293067 P n (y.2 • ((q₁ : 𝓞 L) * w136914 (w.v072991 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2)
      fun y => w.w623945 1 (Z y) := by
  let ρ : ((ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.arrowCongr (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)) (Equiv.refl _)
  refine ⟨?_, ?_⟩
  · have w800729 := w369767.w381272 w601808 fun t => (w945849 (fun τ => w.w293067 P n (τ • ϖ))
      (fun x => w.w293067 P n (x.2 • ((q₁ : 𝓞 L) * w136914 (w.v072991 1) (t x.1) -
        ((q₁ * m : ℕ) : 𝓞 L) * c t x.1)))).trans ρ
    have h1 := w063112.w523873 (w369767.v206528 w800729) ρ.symm
    convert h1 using 1
    · funext o
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    all_goals first | rfl | (classical exact inferInstance)
  · rintro ⟨j, k⟩ τ'
    have w083233 : ∀ a : ℕ, τ' • (a : 𝓞 L) = a := fun a => by
      first
        | simp
        | (rw [← nsmul_one, smul_comm, smul_one])
        | exact map_natCast (MulSemiringAction.toRingHom _ (𝓞 L) τ') a
    have w462571 : ∀ (a : 𝓞 L) (e : ℕ), w.w293067 P n (a ^ e) = w.w293067 P n a ^ e := fun a e => by
      rw [w.w191849 hP, w.w191849 hP, map_pow]
    have hε₁ : 0 ≤ ε₁ := le_trans measureReal_nonneg (hF.2 (0, j) τ')
    refine (w775159 (B := fun o => (∃ x : Fin (r + 1) × ν,
          ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) *
              w.w623945 1 (Z (x.2, l)) o ≠
            w.w623945 1 (X x) o + (q₁ : 𝓞 L) * w136914 (w.v072991 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x) ∨
        ∃ i : Fin (r + 1), F ((i, j), τ') o ≠ w.w293067 P n (τ' • w.w623945 1 (X (i, j)) o)) ?_).trans ?_
    · intro o w713276
      by_contra hc
      push_neg at hc
      obtain ⟨hfr, hFi⟩ := hc
      apply w713276
      have key : w047857.w786356 (w.w293067 P n (τ' • ϖ)) (fun l => w.w293067 P n (τ' • w.w623945 1 (Z (j, l)) o)) =
          fun i => F ((i, j), τ') o + w.w293067 P n (τ' • ((q₁ : 𝓞 L) * w136914 (w.v072991 1) (T o (i, j)) -
            ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, j))) := by
        funext i
        rw [w047857.w524310]
        beta_reduce
        rw [hFi i, ← map_add, ← smul_add, ← add_sub_assoc, ← hfr (i, j)]
        dsimp only
        rw [Finset.smul_sum, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_mul', smul_mul', w.w305434 hP, w.w305434 hP, smul_pow', w083233, w.w541811 hP, w462571]
      show w047857.w786356 (-w.w293067 P n (τ' • ϖ)) (fun i => F ((i, j), τ') o + w.w293067 P n (τ' • ((q₁ : 𝓞 L) *
          w136914 (w.v072991 1) (T o (i, j)) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, j)))) k =
        w.w293067 P n (τ' • w.w623945 1 (Z (j, k)) o)
      rw [← key, w326514]
    · refine (w891172 _ _).trans (add_le_add w512847 ?_)
      refine (w820180 _).trans ?_
      calc ∑ i : Fin (r + 1), v780494 (fun o => F ((i, j), τ') o ≠ w.w293067 P n (τ' • w.w623945 1 (X (i, j)) o))
          ≤ ∑ _i : Fin (r + 1), ε₁ := Finset.sum_le_sum fun i _ => hF.2 (i, j) τ'
        _ = (r + 1) * ε₁ := by simp [Finset.sum_const, nsmul_eq_mul]

end w920300.v493898.w435966
