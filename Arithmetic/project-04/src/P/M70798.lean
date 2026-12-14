import P.M36082
import P.M69612
import P.M01861
import P.M77112
import P.M66268

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580

namespace w439130.w733592.w214604

open w013223

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w494266 {p : ℕ} (m : ℕ) (τ : Fin p → K) : v440608 k m τ 0 = 0 :=
  zero_smul _ _

theorem w579314 {p : ℕ} (m : ℕ) (τ : Fin p → K) (a b : K) :
    a • v440608 k m τ b = v440608 k m τ (a * b) :=
  smul_smul _ _ _

theorem w040860 (Y : v827334 k K) {F : Type} [Field F] [Algebra k F] (T : Finset F)
    (y : Fin (Y.M + 1) → F) : (w454124 Y).w119656 T y :=
  fun _ _ j => j.elim0

theorem w280190 (Y : v827334 k K) {F : Type} [Field F] [Algebra k F] {y : Fin (Y.M + 1) → F}
    (hy : w405265 Y y) {c : F} (hc : c ≠ 0) : w405265 Y fun i => c * y i := by
  refine ⟨fun h => hy.1 (funext fun i => ?_), fun G e hG w860779 => ?_⟩
  · have := congrFun h i
    simpa [hc] using this
  · rw [w306198 hG, hy.2 G e hG w860779, mul_zero]

theorem w134927 {V : w475708 k} (Y : v827334 k V.v777681)
    (ι : Fin (Y.M + 1) → Fin (V.M + 1))
    (hx : ∀ j, (Y.x j : V.w045115) = V.v724479 (ι j) / V.v724479 (ι 0)) (hc : V.v724479 (ι 0) ≠ 0)
    (hsurj : ∀ i, X i ∉ V.ideal → ∃ j, ι j = i) {F : Type} [Field F] [Algebra k F]
    {y : Fin (V.M + 1) → F} (hy : V.w884527 y) : w405265 Y (y ∘ ι) := by
  refine ⟨fun h0 => ?_, fun H e hH w708344 => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
    have w598021 : X i ∉ V.ideal := fun w598021 => hi (by simpa using hy.2 _ w598021)
    obtain ⟨j, rfl⟩ := hsurj i w598021
    exact hi (congrFun h0 j)
  · rw [← aeval_rename]
    exact hy.2 _ ((w964460 V Y ι hx hc hH).1 w708344)

theorem w088089 (hFI : w665913) [CharZero k] (hk : (⊤ : IntermediateField ℚ k).FG)
    (Y : v827334 k K) (Δ : w546665 Y) {n m : ℕ} (hn : 0 < n) (w592256 : w502629 k K n)
    (ω : Fin (n + 1) → w187923 k K n m) (hind : w816067 k n m ω)
    (hreg : ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → Δ.v024771 O (ω i)) :
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {r : Fin (Y.M + 1) → F | r 0 = 1 ∧ w405265 Y r ∧ aeval r G ≠ 0 ∧ Δ.w119656 T r}.Finite := by
  classical
  obtain ⟨s, hs⟩ := w592256
  obtain ⟨w038838, g, hg, w695476⟩ := hind
  obtain ⟨f₀, hf₀⟩ := w401239 hs m (ω 0)
  have w267800 : f₀ ≠ 0 := by
    rintro rfl
    exact w038838 (hf₀.trans (w494266 _ _))
  let f : Fin (n + 1) → K := Fin.cons f₀ fun i => g i * f₀
  have w462571 : ∀ i, ω i = v440608 k m s (f i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hf₀
    · rw [w695476, hf₀, w579314]
      rfl
  have w423081 : Δ.w778047 m s f := by
    refine ⟨hn, ?_, fun i O hO => (w462571 i) ▸ hreg i O hO⟩
    have h : (fun i => v440608 k m s (f i)) = ω := funext fun i => (w462571 i).symm
    rw [h]
    exact ⟨w038838, g, hg, w695476⟩
  obtain ⟨Q, P, hQ, hP⟩ := w387302 Y f
  have w513159 : ∀ i, (P i).totalDegree ≤ Finset.univ.sup fun i => (P i).totalDegree :=
    fun i => Finset.le_sup (f := fun i => (P i).totalDegree) (Finset.mem_univ i)
  choose q w348626 hqv using fun i => w557218 (P i) (w513159 i)
  have hq : ∀ i, (q i).IsHomogeneous (Finset.univ.sup fun i => (P i).totalDegree) ∧
      aeval Y.x (q i) = aeval Y.x Q * f i := fun i =>
    ⟨w348626 i, by rw [hqv i _ Y.x Y.x_zero, ← hP i, mul_comm]⟩
  obtain ⟨G, w139606, w941003, w860779, hfin⟩ := hFI k K Y Δ n m _ s f q (aeval Y.x Q) hk w423081 hQ hq
  have hP0 : aeval Y.x (P 0) ≠ 0 := by
    rw [← hP 0]
    exact mul_ne_zero w267800 hQ
  have hgx : (fun i => aeval Y.x (P i.succ) / aeval Y.x (P 0)) = g := by
    funext i
    rw [← hP, ← hP]
    change g i * f₀ * aeval Y.x Q / (f₀ * aeval Y.x Q) = g i
    field_simp
  choose R w537191 w875168 using fun j : Fin (Y.M + 1) => w131308 hg ⟨s, hs⟩ (Y.x j)
  let D := Finset.univ.sup fun j => (Finset.range ((R j).natDegree + 1)).sup
    fun l => ((R j).coeff l).totalDegree
  have w348618 : ∀ j l, ((R j).coeff l).totalDegree ≤ D := by
    intro j l
    by_cases hl : l ≤ (R j).natDegree
    · exact le_trans (Finset.le_sup (f := fun l => ((R j).coeff l).totalDegree)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))
        (Finset.le_sup (f := fun j => (Finset.range ((R j).natDegree + 1)).sup
          fun l => ((R j).coeff l).totalDegree) (Finset.mem_univ j))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hl), totalDegree_zero]
      exact Nat.zero_le _
  choose H hH using fun j l => w184141 ((R j).coeff l) (w348618 j l) (P 0)
    fun i => P i.succ
  let Rel : Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k := fun j =>
    ∑ l ∈ Finset.range ((R j).natDegree + 1), H j l * X j ^ l
  let W : MvPolynomial (Fin (Y.M + 1)) k := P 0 * ∏ j, H j (R j).natDegree
  have w831082 : ∀ j (S : Type) [Field S] [Algebra k S] (z : Fin (Y.M + 1) → S), aeval z (P 0) ≠ 0 →
      aeval z (Rel j) = aeval z (P 0) ^ D * (R j).eval₂
        (aeval fun i => aeval z (P i.succ) / aeval z (P 0) :
          MvPolynomial (Fin n) k →ₐ[k] S).toRingHom (z j) := by
    intro j S _ _ z hz
    simp only [Rel, map_sum, map_mul, map_pow, aeval_X, hH j _ S z hz,
      Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [mul_assoc]
  have w687556 : ∀ j (S : Type) [Field S] [Algebra k S] (z : Fin (Y.M + 1) → S), aeval z (P 0) ≠ 0 →
      aeval z (H j (R j).natDegree) = aeval z (P 0) ^ D *
        aeval (fun i => aeval z (P i.succ) / aeval z (P 0)) (R j).leadingCoeff := by
    intro j S _ _ z hz
    rw [hH j _ S z hz, Polynomial.coeff_natDegree]
  have w530914 : ∀ j, aeval Y.x (Rel j) = 0 := by
    intro j
    rw [w831082 j K Y.x hP0, hgx, w875168 j, mul_zero]
  have hWx : aeval Y.x W ≠ 0 := by
    simp only [W, map_mul, map_prod]
    refine mul_ne_zero hP0 (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
    rw [w687556 j K Y.x hP0, hgx]
    exact mul_ne_zero (pow_ne_zero _ hP0) (w537191 j)
  obtain ⟨w487446, w380926, w568289⟩ := w557218 W le_rfl
  refine ⟨G * w487446, _, w941003.mul w380926, by rw [map_mul, w568289 _ Y.x Y.x_zero]; exact mul_ne_zero w860779 hWx,
    fun F _ _ T hF => ?_⟩
  let Poly : Fin (Y.M + 1) → (Fin n → F) → Polynomial F := fun j v =>
    (R j).map (aeval v : MvPolynomial (Fin n) k →ₐ[k] F).toRingHom
  refine ((hfin F T hF).biUnion fun v _ => w986784 fun j => Poly j v).subset ?_
  rintro r ⟨hr0, hr, w764960, w045884⟩
  rw [map_mul, w568289 _ r hr0] at w764960
  have w076686 := right_ne_zero_of_mul w764960
  simp only [W, map_mul, map_prod] at w076686
  have w518737 : aeval r (P 0) ≠ 0 := left_ne_zero_of_mul w076686
  have w975158 : ∀ j, aeval r (H j (R j).natDegree) ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul w076686) j (Finset.mem_univ j)
  refine Set.mem_biUnion (x := fun i => aeval r (P i.succ) / aeval r (P 0))
    ⟨r, hr, left_ne_zero_of_mul w764960, w045884, fun i => ?_⟩ fun j => ⟨?_, ?_⟩
  · rw [hqv 0 _ r hr0, hqv i.succ _ r hr0]
    exact div_mul_cancel₀ _ w518737
  · intro h0
    have h1 := congrArg (fun p => Polynomial.coeff p (R j).natDegree) h0
    simp only [Poly, Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at h1
    apply w975158 j
    rw [w687556 j F r w518737]
    exact mul_eq_zero_of_right _ h1
  · have h1 := w660088 Y hr hr0 (w530914 j)
    rw [w831082 j F r w518737] at h1
    simp only [Poly, Polynomial.eval_map]
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ w518737)

theorem w099087 (hFI : w665913) [CharZero k] (hk : (⊤ : IntermediateField ℚ k).FG)
    (Y : v827334 k K) {n : ℕ} (hn : 0 < n) (hgt : w612203 k K n) :
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F], (⊤ : IntermediateField k F).FG →
        {r : Fin (Y.M + 1) → F | r 0 = 1 ∧ w405265 Y r ∧ aeval r G ≠ 0}.Finite := by
  obtain ⟨w592256, m, ω, hind, hreg⟩ := hgt
  obtain ⟨G, e, hG, w860779, hfin⟩ := w088089 hFI hk Y (w454124 Y) hn w592256 ω hind
    fun i O hO => w321350 Y O (hreg i O hO)
  exact ⟨G, e, hG, w860779, fun F _ _ hF => (hfin F ∅ hF).subset
    fun r hr => ⟨hr.1, hr.2.1, hr.2.2, w040860 Y ∅ r⟩⟩

end w439130.w733592.w214604

namespace w439130.w733592

open w214604 w013223

theorem w368335 : w354198 := by
  classical
  intro hFI k _ _ V n hn hk hgt
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := w144128 V
  have hc0 : V.v724479 (ι 0) ≠ 0 := (w261923 V _).not.2 (hι 0)
  obtain ⟨G, e, hG, w860779, hfin⟩ := w099087 hFI hk Y hn hgt
  have hGX : (G * X 0).IsHomogeneous (e + 1) := hG.mul (isHomogeneous_X _ _)
  refine ⟨rename ι (G * X 0), e + 1, hGX.rename_isHomogeneous, fun hmem => ?_, fun F _ _ hF => ?_⟩
  · have h := (w964460 V Y ι hx hc0 hGX).2 hmem
    rw [map_mul, aeval_X, Y.x_zero, mul_one] at h
    exact w860779 h
  let φ : Projectivization F (Fin (V.M + 1) → F) → Fin (Y.M + 1) → F :=
    fun x j => (x.rep (ι 0))⁻¹ * x.rep (ι j)
  have w713276 : ∀ x : Projectivization F (Fin (V.M + 1) → F),
      aeval x.rep (rename ι (G * X 0)) ≠ 0 → x.rep (ι 0) ≠ 0 ∧ aeval (x.rep ∘ ι) G ≠ 0 := by
    intro x h
    rw [aeval_rename, map_mul, aeval_X] at h
    exact ⟨right_ne_zero_of_mul h, left_ne_zero_of_mul h⟩
  refine Set.Finite.of_finite_image (f := φ) ((hfin F hF).subset ?_) ?_
  · rintro _ ⟨x, ⟨hxV, w895189⟩, rfl⟩
    obtain ⟨hy0, w986095⟩ := w713276 x w895189
    refine ⟨inv_mul_cancel₀ hy0, w280190 Y (w134927 Y ι hx hc0 hsurj hxV)
      (inv_ne_zero hy0), ?_⟩
    change aeval (fun i => (x.rep (ι 0))⁻¹ * (x.rep ∘ ι) i) G ≠ 0
    rw [w306198 hG]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hy0)) w986095
  · rintro x ⟨hxV, w895189⟩ x' ⟨w074868, w572698⟩ hxx'
    have hy0 := (w713276 x w895189).1
    have w049452 := (w713276 x' w572698).1
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x', Projectivization.mk_eq_mk_iff']
    refine ⟨x.rep (ι 0) * (x'.rep (ι 0))⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hi : X i ∈ V.ideal
    · have h1 := hxV.2 _ hi
      have w860464 := w074868.2 _ hi
      rw [aeval_X] at h1 w860464
      rw [h1, w860464, mul_zero]
    · obtain ⟨j, rfl⟩ := hsurj i hi
      have h := congrFun hxx' j
      simp only [φ] at h
      rw [mul_assoc, ← h, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul]

end w439130.w733592
