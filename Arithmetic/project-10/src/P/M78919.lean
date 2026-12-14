module
public import P.M84017

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v879065.w295280
open NumberField Module w351061 Filter Height

theorem w557432 {K F : Type} [Field K] [Field F] (z : v294081 K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem v511997 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 1 = 1 := by
  rw [w557432 z (one_mem z.A)]
  exact map_one z.φ

theorem v854966 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [w557432 z (add_mem hx hy), w557432 z hx, w557432 z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem v939105 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [w557432 z (mul_mem hx hy), w557432 z hx, w557432 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem w543819 {K : Type} [Field K] [CharZero K] {M : ℕ} (x : Fin M → K)
    (h : IntermediateField.adjoin ℚ (Set.range x) = ⊤) : Countable K := by
  haveI : Countable (MvPolynomial (Fin M) ℚ) :=
    inferInstanceAs (Countable (AddMonoidAlgebra ℚ (Fin M →₀ ℕ)))
  have hs : Function.Surjective fun p : MvPolynomial (Fin M) ℚ × MvPolynomial (Fin M) ℚ =>
      MvPolynomial.aeval x p.1 / MvPolynomial.aeval x p.2 := by
    intro y
    have hy : y ∈ IntermediateField.adjoin ℚ (Set.range x) := h ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨p, rfl⟩ := hr
    obtain ⟨q, rfl⟩ := hs
    exact ⟨(p, q), rfl⟩
  exact hs.countable

theorem w035952 {F : Type} [Field F] [NumberField F] (x : F) : logHeight₁ x = finrank ℚ F * ht x := by
  have h : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  unfold ht
  field_simp

end w439130.V.w564828.v879065.w295280

namespace w439130.V.w564828.v879065
open NumberField Module w351061 Filter Height w295280

theorem w259263 : w295280 := by
  classical
  intro w767336 w107972 w775088 w721131 hle hno d
  unfold w389554
  intro P B _ u hu w083319 ε hε
  by_contra hcon
  have key : ∀ (G : Finset P.K) (C : ℝ), ∃ (F : Type) (_ : Field F) (_ : NumberField F) (z : v294081 P.K F)
      (a : InfinitePlace F → B) (b : FinitePlace F → B), finrank ℚ F = d ∧ (∀ g ∈ G, g ∈ z.A) ∧
      ε * logHeight (fun k => z.val (P.x k)) + (Real.log |(discr F : ℝ)| + C) <
        w449595 (fun β => z.val (P.w965591 (u β))) (fun β k => z.val (u β k)) a b := by
    intro G C
    by_contra h
    refine hcon ⟨G, fun d' hd' => ⟨C, fun F _ _ hF z hG _ a b => ?_⟩⟩
    rw [Set.mem_singleton_iff] at hd'
    exact not_lt.mp fun hlt => h ⟨F, _, _, z, a, b, hF.trans hd', hG, hlt⟩
  haveI := w543819 P.x P.w501751
  obtain ⟨e, he⟩ := exists_surjective_nat P.K
  choose F instF w614896 z a b w795580 hG w619423 using fun i : ℕ => key ((Finset.range (i + 1)).image e) i
  have hd : 0 < d := by
    rw [← w795580 0]
    exact Module.finrank_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hmem : ∀ y, ∀ᶠ i in (U : Filter ℕ), y ∈ (z i).A := by
    intro y
    obtain ⟨k, rfl⟩ := he y
    exact ((eventually_ge_atTop k).mono fun i hi => hG i _
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))).filter_mono hU
  have hsub : ∀ S : Finset P.K, ∀ᶠ i in (U : Filter ℕ), ∀ g ∈ S, g ∈ (z i).A := fun S =>
    (eventually_all_finset S).2 fun g _ => hmem g
  let J : ℕ → ℝ := fun i => logHeight fun k => (z i).val (P.x k)
  have w632629 : ∀ i, 0 ≤ J i := fun i => logHeight_nonneg _
  have hcs : ∀ i, ∑ k, ht ((z i).val (P.x k)) ≤ ((P.M : ℝ) + 1) * (J i / d) := by
    intro i
    have h0 : (fun k => (z i).val (P.x k)) 0 = 1 := by
      simp only [P.x_zero]
      exact v511997 _
    calc ∑ k, ht ((z i).val (P.x k)) ≤ ∑ _k : Fin (P.M + 1), J i / d := Finset.sum_le_sum fun k _ => by
          unfold ht
          rw [w795580 i]
          gcongr
          exact w721131 (F i) P.M (fun k => (z i).val (P.x k)) h0 k
      _ = ((P.M : ℝ) + 1) * (J i / d) := by simp
  have w062830 : ∀ y : P.K, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in (U : Filter ℕ), ht ((z i).val y) ≤ C * (1 + ((P.M : ℝ) + 1) * (J i / d)) := by
    intro y
    obtain ⟨G, C, hC, w094850⟩ := w775088 P.K (Fin (P.M + 1)) P.x {y} (by
      intro f _
      rw [P.w501751]
      exact IntermediateField.mem_top)
    refine ⟨C, hC, (hsub G).mono fun i hi => ?_⟩
    exact (w094850 (F i) (z i) hi y (Finset.mem_singleton_self y)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hcs i]) hC)
  have hD : ∀ i, 0 ≤ Real.log |(discr (F i) : ℝ)| := fun i =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero (F i)))
  obtain ⟨G, C, hC, w094850⟩ := w775088 P.K (Fin (P.M + 1)) P.x (Finset.univ.image fun β => P.w965591 (u β)) (by
    intro f _
    rw [P.w501751]
    exact IntermediateField.mem_top)
  have w800715 : ∀ᶠ i in (U : Filter ℕ),
      ((i : ℕ) : ℝ) < Fintype.card B * (C * d + C * ((P.M : ℝ) + 1) * J i) := by
    filter_upwards [hsub G] with i hi
    have w596599 := hle (F i) B (Fin P.n) (fun β => (z i).val (P.w965591 (u β)))
      (fun β k => (z i).val (u β k)) (a i) (b i)
    have hb : ∀ β, logHeight₁ ((z i).val (P.w965591 (u β))) ≤
        d * (C * (1 + ((P.M : ℝ) + 1) * (J i / d))) := by
      intro β
      rw [w035952, w795580 i]
      exact mul_le_mul_of_nonneg_left ((w094850 (F i) (z i) hi _
        (Finset.mem_image_of_mem _ (Finset.mem_univ β))).trans
        (mul_le_mul_of_nonneg_left (by linarith [hcs i]) hC)) (Nat.cast_nonneg d)
    have hsum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => hb β
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have e1 : (d : ℝ) * (C * (1 + ((P.M : ℝ) + 1) * (J i / d))) = C * d + C * ((P.M : ℝ) + 1) * J i := by
      field_simp
    rw [e1] at hsum
    have := w619423 i
    have w443773 : 0 ≤ ε * J i := mul_nonneg hε.le (w632629 i)
    have := hD i
    linarith
  have w513829 : Tendsto J (U : Filter ℕ) atTop := by
    rw [tendsto_atTop]
    intro R
    have hK : 0 ≤ (Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) := by positivity
    filter_upwards [w800715, (eventually_ge_atTop
      ⌈(Fintype.card B : ℝ) * (C * d) + ((Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) + 1) * R⌉₊).filter_mono hU]
      with i hi hi'
    have h1 : (Fintype.card B : ℝ) * (C * d) + ((Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) + 1) * R ≤ i :=
      (Nat.le_ceil _).trans (by exact_mod_cast hi')
    have h2 : ((Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) + 1) * R <
        ((Fintype.card B : ℝ) * C * ((P.M : ℝ) + 1) + 1) * J i := by
      nlinarith [w632629 i]
    exact (lt_of_mul_lt_mul_left h2 (by positivity)).le
  obtain ⟨𝔸⟩ := w767336 U J F w513829
  obtain ⟨-, -, -, -, hinj, -⟩ := w107972 U J F 𝔸
  have hι : ∀ y : P.K, ∃ t : 𝔸.L, ∀ᶠ i in (U : Filter ℕ), 𝔸.val i t = (z i).val y := by
    intro y
    obtain ⟨C, hC, w099918⟩ := w062830 y
    refine 𝔸.complete (fun i => (z i).val y) (C * (1 + ((P.M : ℝ) + 1) / d)) ?_
    filter_upwards [w099918, w513829.eventually_ge_atTop 1] with i h1 h2
    calc ht ((z i).val y) ≤ C * (1 + ((P.M : ℝ) + 1) * (J i / d)) := h1
      _ ≤ C * (J i + ((P.M : ℝ) + 1) * (J i / d)) := by gcongr
      _ = C * (1 + ((P.M : ℝ) + 1) / d) * J i := by ring
  choose w530179 w006292 using hι
  have h1 : w530179 1 = 1 := hinj _ _ (by
    filter_upwards [w006292 1, 𝔸.val_one] with i h h'
    rw [h, h', v511997])
  have hmul : ∀ y y', w530179 (y * y') = w530179 y * w530179 y' := fun y y' => hinj _ _ (by
    filter_upwards [w006292 (y * y'), w006292 y, w006292 y', 𝔸.val_mul (w530179 y) (w530179 y'), hmem y, hmem y']
      with i h hy hy' hm my w008352
    rw [h, hm, hy, hy', v939105 _ my w008352])
  have w081924 : ∀ y y', w530179 (y + y') = w530179 y + w530179 y' := fun y y' => hinj _ _ (by
    filter_upwards [w006292 (y + y'), w006292 y, w006292 y', 𝔸.val_add (w530179 y) (w530179 y'), hmem y, hmem y']
      with i h hy hy' hm my w008352
    rw [h, hm, hy, hy', v854966 _ my w008352])
  have h0 : w530179 0 = 0 := by
    have h := w081924 0 0
    rw [add_zero] at h
    linear_combination -h
  let ι : P.K →+* 𝔸.L :=
    { toFun := w530179, map_one' := h1, map_mul' := hmul, map_zero' := h0, map_add' := w081924 }
  let 𝒰 : v665907.v249888 P := { B := B, u := u, ne_zero := hu, w258796 := w083319 }
  have hj : ∀ᶠ i in (U : Filter ℕ), ∀ β, 𝔸.val i (w530179 (P.w965591 (u β))) = (z i).val (P.w965591 (u β)) :=
    eventually_all.2 fun β => w006292 _
  have hu' : ∀ᶠ i in (U : Filter ℕ), ∀ β k, 𝔸.val i (w530179 (u β k)) = (z i).val (u β k) :=
    eventually_all.2 fun β => eventually_all.2 fun k => w006292 _
  have w865349 : ∀ᶠ i in (U : Filter ℕ), ∃ a b, ε * J i + Real.log |(discr (F i) : ℝ)| <
      w449595 (fun β => 𝔸.val i (ι (P.w965591 (𝒰.u β)))) (fun β k => 𝔸.val i (ι (𝒰.u β k))) a b := by
    filter_upwards [hj, hu'] with i e1 e2
    refine ⟨a i, b i, ?_⟩
    have f1 : (fun β => 𝔸.val i (ι (P.w965591 (𝒰.u β)))) = fun β => (z i).val (P.w965591 (u β)) :=
      funext e1
    have f2 : (fun β k => 𝔸.val i (ι (𝒰.u β k))) = fun β k => (z i).val (u β k) :=
      funext fun β => funext (e2 β)
    rw [f1, f2]
    have := w619423 i
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  exact (hno P 𝒰 d ε hε).elim
    { U := U, J := J, tendsto := w513829, F := F, degree := w795580, 𝔸 := 𝔸, ι := ι, w865349 := w865349 }

end w439130.V.w564828.v879065
