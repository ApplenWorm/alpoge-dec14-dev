import Mathlib
import P.M64212

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

section Closure

variable {E : Type}

private def w165938 (Q : (E → ℂ) → Prop) : Prop :=
  (∀ c : ℂ, Q fun _ => c) ∧ (∀ f g, Q f → Q g → Q fun w => f w + g w) ∧
    ∀ f g, Q f → Q g → Q fun w => f w * g w

private theorem w165938.v121055 {Q : (E → ℂ) → Prop} (hQ : w165938 Q) {f g : E → ℂ}
    (hf : Q f) (hg : Q g) : Q fun w => f w - g w := by
  have h := hQ.2.1 _ _ hf (hQ.2.2 _ _ (hQ.1 (-1)) hg)
  simpa [sub_eq_add_neg] using h

private theorem w165938.v078602 {Q : (E → ℂ) → Prop} (hQ : w165938 Q) {ι : Type}
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, Q (f i)) : Q fun w => ∑ i ∈ s, f i w := by
  have h := Finset.sum_induction (s := s) f Q (fun a b ha hb => hQ.2.1 a b ha hb) (hQ.1 0)
    fun i _ => hf i
  convert h using 1
  funext w
  rw [Finset.sum_apply]

private theorem w165938.v227210 {Q : (E → ℂ) → Prop} (hQ : w165938 Q) {ι : Type}
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, Q (f i)) : Q fun w => ∏ i ∈ s, f i w := by
  have h := Finset.prod_induction (s := s) f Q (fun a b ha hb => hQ.2.2 a b ha hb) (hQ.1 1)
    fun i _ => hf i
  convert h using 1
  funext w
  rw [Finset.prod_apply]

private theorem w165938.det {Q : (E → ℂ) → Prop} (hQ : w165938 Q) {m : Type} [Fintype m]
    [DecidableEq m] (A : E → Matrix m m ℂ) (hA : ∀ i j, Q fun w => A w i j) :
    Q fun w => (A w).det := by
  simp_rw [Matrix.det_apply']
  exact hQ.v078602 Finset.univ
    (fun (σ : Equiv.Perm m) w => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A w (σ i) i)
    fun σ => hQ.2.2 _ _ (hQ.1 _) (hQ.v227210 Finset.univ (fun i w => A w (σ i) i) fun i => hA _ _)

private theorem w165938.v142131 {Q : (E → ℂ) → Prop} (hQ : w165938 Q) {m : Type}
    [Fintype m] [DecidableEq m] (A : E → Matrix m m ℂ) (hA : ∀ i j, Q fun w => A w i j)
    (i j : m) : Q fun w => (A w).adjugate i j := by
  simp_rw [Matrix.adjugate_apply]
  refine hQ.det (fun w => (A w).updateRow j (Pi.single i 1)) fun r c => ?_
  by_cases h : r = j
  · subst h
    simpa using hQ.1 ((Pi.single i (1 : ℂ) : m → ℂ) c)
  · simpa [Matrix.updateRow_ne h] using hA r c

private theorem w165938.v487987 {Q : (E → ℂ) → Prop} (hQ : w165938 Q) {m k : Type}
    [Fintype k] (A : E → Matrix m k ℂ) (v : E → k → ℂ) (hA : ∀ i j, Q fun w => A w i j)
    (w573381 : ∀ j, Q fun w => v w j) (l : m) : Q fun w => (A w *ᵥ v w) l := by
  simp only [Matrix.mulVec, dotProduct]
  exact hQ.v078602 Finset.univ (fun j w => A w l j * v w j) fun j => hQ.2.2 _ _ (hA l j) (w573381 j)

private theorem w297415 {n ι : Type} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ →ₗ[ℂ] (ι → ℂ)) (X : Matrix n n ℂ) (l : ι) :
    P X l = ∑ p, ∑ q, X p q * P (Matrix.single p q 1) l := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hs : Matrix.single p q (X p q) = X p q • Matrix.single p q (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, Pi.smul_apply, smul_eq_mul]

private theorem w165938.v423472 {Q : (E → ℂ) → Prop} (hQ : w165938 Q) {n ι : Type}
    [Fintype n] [DecidableEq n] (P : Matrix n n ℂ →ₗ[ℂ] (ι → ℂ)) (A : E → Matrix n n ℂ)
    (hA : ∀ i j, Q fun w => A w i j) (l : ι) : Q fun w => P (A w) l := by
  have w990265 : (fun w => P (A w) l) = fun w => ∑ p, ∑ q, A w p q * P (Matrix.single p q 1) l :=
    funext fun w => w297415 P (A w) l
  rw [w990265]
  exact hQ.v078602 Finset.univ (fun p w => ∑ q, A w p q * P (Matrix.single p q 1) l) fun p =>
    hQ.v078602 Finset.univ (fun q w => A w p q * P (Matrix.single p q 1) l) fun q =>
      hQ.2.2 _ _ (hA p q) (hQ.1 _)

end Closure

private theorem w161182 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) : w165938 fun f : E → ℂ => AnalyticAt ℂ f x :=
  ⟨fun _ => analyticAt_const, fun _ _ hf hg => hf.add hg, fun _ _ hf hg => hf.mul hg⟩

private theorem w653605 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Set E) : w165938 fun f : E → ℂ => AnalyticOnNhd ℂ f D :=
  ⟨fun _ => analyticOnNhd_const, fun _ _ hf hg => hf.add hg, fun _ _ hf hg => hf.mul hg⟩

private theorem w893502 (n0 : w314287) {d : Type} (D : Set (d → ℂ)) :
    w165938 fun f : (d → ℂ) → ℂ => w305501 D f := by
  refine ⟨fun c => ?_, fun f g hf hg => ((n0 _ _ D id).2.2.1 f g hf hg).1,
    fun f g hf hg => ((n0 _ _ D id).2.2.1 f g hf hg).2⟩
  show w073487 D id fun _ => c
  simpa using (n0 _ _ D id).2.1 (MvPolynomial.C c)

private theorem w817195 {d V : Type} [Fintype d] [AddCommGroup V]
    [Module ℂ V] (v : ℂ → d → V) (Δ : Set ℂ) (hΔ : Δ.Nonempty) :
    ∃ w780697 ∈ Δ, ∃ K : Finset d, LinearIndependent ℂ (fun k : K => v w780697 k) ∧
      ∀ u ∈ Δ, ∀ K' : Finset d, LinearIndependent ℂ (fun k : K' => v u k) → K'.card ≤ K.card := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ u ∈ Δ, ∃ K : Finset d, K.card = m ∧ LinearIndependent ℂ (fun k : K => v u k)
  obtain ⟨u0, hu0⟩ := hΔ
  have h0 : P 0 := ⟨u0, hu0, ∅, rfl, linearIndependent_empty_type⟩
  obtain ⟨w780697, hu2, K, hK, hind⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card d)) h0
  exact ⟨w780697, hu2, K, hind, fun u hu K' hK' =>
    hK ▸ Nat.le_findGreatest (Finset.card_le_univ K') ⟨u, hu, K', rfl, hK'⟩⟩

private theorem w901787 {d V : Type} [AddCommGroup V] [Module ℂ V] [DecidableEq d]
    (v : d → V) (K : Finset d) (hK : LinearIndependent ℂ fun k : K => v k)
    (hmax : ∀ K' : Finset d, LinearIndependent ℂ (fun k : K' => v k) → K'.card ≤ K.card)
    (i : d) : v i ∈ Submodule.span ℂ (Set.range fun k : K => v k) := by
  by_contra h
  have hi : i ∉ K := fun hi => h (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have w627888 : LinearIndepOn ℂ v (insert i (K : Set d)) :=
    LinearIndepOn.insert hK (by rwa [Set.image_eq_range])
  rw [← Finset.coe_insert] at w627888
  have hle := hmax (insert i K) w627888
  rw [Finset.card_insert_of_notMem hi] at hle
  omega

theorem w838080 : w460508 := by
  intro _ n0 n1 d n _ _ ω a Δ D w691869 w877291 w838326
  classical
  obtain ⟨w780697, hu2, K, w285781, w560526⟩ :=
    w817195 (fun u j => ω j (a u)) Δ w691869.ne
  have w943480 : a w780697 ∈ D := w691869.maps hu2
  let L := Fintype.linearCombination ℂ (fun k : K => ω k (a w780697))
  have w441061 : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    funext k
    exact Fintype.linearIndependent_iff.1 w285781 c (by simpa [L, Fintype.linearCombination_apply] using hc) k
  obtain ⟨P, hP⟩ := L.exists_leftInverse_of_injective w441061
  have w775671 : ∀ k : K, P (ω k (a w780697)) = Pi.single k 1 := by
    intro k
    have h1 : L (Pi.single k 1) = ω k (a w780697) := by
      simp [L, Fintype.linearCombination_apply_single]
    rw [← h1, ← LinearMap.comp_apply, hP, LinearMap.id_apply]
  obtain ⟨M, hM⟩ : ∃ M : (d → ℂ) → Matrix K K ℂ, ∀ w, M w = Matrix.of fun (l k : K) => P (ω k w) l :=
    ⟨_, fun _ => rfl⟩
  have hM1 : M (a w780697) = 1 := by
    ext l k
    rw [hM, Matrix.of_apply, w775671, Pi.single_apply, Matrix.one_apply]
  have w077374 : ∀ w (c : K → ℂ), P (∑ k, c k • ω k w) = M w *ᵥ c := by
    intro w c
    funext l
    simp [hM, Matrix.mulVec, dotProduct, map_sum, Finset.sum_apply, mul_comm]
  have hindep : ∀ w, (M w).det ≠ 0 → LinearIndependent ℂ (fun k : K => ω k w) := by
    intro w w557112
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have w406952 : M w *ᵥ c = 0 := by rw [← w077374, hc, map_zero]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero w557112 w406952)
  obtain ⟨δ, hδ⟩ : ∃ δ : d → n → n → (d → ℂ) → ℂ, ∀ i p q w, δ i p q w =
      (M w).det * ω i w p q - ∑ k, ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q :=
    ⟨_, fun _ _ _ _ => rfl⟩
  have closed : ∀ Q : ((d → ℂ) → ℂ) → Prop, w165938 Q → (∀ j p q, Q fun w => ω j w p q) →
      Q (fun w => (M w).det) ∧ (∀ i k, Q fun w => ((M w).adjugate *ᵥ P (ω i w)) k) ∧
        ∀ i p q, Q (δ i p q) := by
    intro Q hQ w023342
    have w187191 : ∀ l k, Q fun w => M w l k := by
      intro l k
      simp only [hM, Matrix.of_apply]
      exact hQ.v423472 P (ω k) (w023342 k) l
    have hadj : ∀ i k, Q fun w => ((M w).adjugate *ᵥ P (ω i w)) k := fun i k =>
      hQ.v487987 _ _ (hQ.v142131 M w187191) (fun l => hQ.v423472 P (ω i) (w023342 i) l) k
    refine ⟨hQ.det M w187191, hadj, fun i p q => ?_⟩
    have w990265 : δ i p q = fun w =>
        (M w).det * ω i w p q - ∑ k, ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q :=
      funext (hδ i p q)
    rw [w990265]
    exact hQ.v121055 (hQ.2.2 _ _ (hQ.det M w187191) (w023342 i p q))
      (hQ.v078602 Finset.univ (fun k w => ((M w).adjugate *ᵥ P (ω i w)) k * ω k w p q) fun k =>
        hQ.2.2 _ _ (hadj i k) (w023342 k p q))
  have w552858 := closed _ (w161182 (a w780697)) fun j p q => w877291 j p q (a w780697) w943480
  have w408410 := closed _ (w653605 D) fun j p q => w877291 j p q
  have w153870 := closed _ (w893502 n0 D) fun j p q => w838326 j p q
  have w090100 : (M (a w780697)).det ≠ 0 := by rw [hM1, Matrix.det_one]; exact one_ne_zero
  have w016424 : ∀ᶠ w in 𝓝 (a w780697), (M w).det ≠ 0 := w552858.1.continuousAt.eventually_ne w090100
  have w638746 : ∀ i p q, ∀ᶠ u in 𝓝 w780697, a u ∈ D ∧ δ i p q (a u) = 0 := by
    intro i p q
    have hΔ : ∀ᶠ u in 𝓝 w780697, u ∈ Δ := w691869.isOpen.mem_nhds hu2
    have w069256 : ∀ᶠ u in 𝓝 w780697, (M (a u)).det ≠ 0 :=
      (w691869.w464246 w780697 hu2).continuousAt.tendsto.eventually w016424
    filter_upwards [hΔ, w069256] with u hu w557112
    refine ⟨w691869.maps hu, ?_⟩
    have w477261 := w901787 (fun j => ω j (a u)) K (hindep _ w557112)
      (fun K' hK' => w560526 u hu K' hK') i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 w477261
    have hPi : P (ω i (a u)) = M (a u) *ᵥ c := by rw [← hc, w077374]
    have hadj : (M (a u)).adjugate *ᵥ P (ω i (a u)) = (M (a u)).det • c := by
      rw [hPi, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hentry : ω i (a u) p q = ∑ k, c k * ω k (a u) p q := by
      rw [← hc, Matrix.sum_apply]
      simp [Matrix.smul_apply]
    rw [hδ, hadj, hentry, Finset.mul_sum]
    simp [mul_assoc]
  have w579418 : ∀ i p q, ∀ w ∈ D, δ i p q w = 0 := fun i p q =>
    (n1 d).1 D (δ i p q) a w780697 w691869.w575932 w691869.conv.isPreconnected (w408410.2.2 i p q)
      (w153870.2.2 i p q) (w691869.ind w780697 hu2) (w638746 i p q)
  refine ⟨w780697, hu2, K, fun i k w => ((M w).det)⁻¹ * ((M w).adjugate *ᵥ P (ω i w)) k,
    fun i k => (w552858.1.inv w090100).mul (w552858.2.1 i k), ?_⟩
  filter_upwards [w016424, w691869.w575932.mem_nhds w943480] with w w557112 w669210
  refine ⟨hindep w w557112, fun i => ?_⟩
  ext p q
  have h := w579418 i p q w w669210
  rw [hδ] at h
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, eq_comm, inv_mul_eq_iff_eq_mul₀ w557112]
  linear_combination -h

end w810138.w468798
