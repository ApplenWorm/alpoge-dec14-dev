import P.M05259
import P.M28784

noncomputable section

open Metric Set

namespace w439130.w705092.Cone
open v746865
open w772194 (w142498)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

section Algebra
variable {y : Fin d → K} (A : v420879 k y n) {R : Subalgebra k K}

private lemma w813481 (b : Fin A.N) (i : Fin A.M) : A.w i / A.σ b ∈ A.ring b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

private lemma w624591 (hR : A.w077896 R) (b : Fin A.N) : A.ring b ≤ R := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simpa only [div_eq_mul_inv, SetLike.mem_coe] using R.mul_mem (hR.1 i) (hR.2.2 b).1

private lemma w796281 {c : ℕ} (hc : A.w650763 c) : 0 < A.N := by
  obtain ⟨b, -⟩ := hc.1 ⊤ fun _ => trivial
  exact Fin.pos b

end Algebra

variable [Algebra k ℂ]

section Values
variable {R : Subalgebra k K}

private lemma w557432 {s : K} (hs : s ∈ R) (φ : w703009 R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp only [w703009.val, hs, dite_true]

private lemma v511997 (φ : w703009 R) : φ.val (1 : K) = 1 := by
  rw [w557432 R.one_mem]; exact map_one (show R →ₐ[k] ℂ from φ)

private lemma v939105 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : w703009 R) : φ.val (s * t) = φ.val s * φ.val t := by
  rw [w557432 (R.mul_mem hs ht), w557432 hs, w557432 ht]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma v855644 {s : K} (hs : s ∈ R) (m : ℕ) (φ : w703009 R) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [w557432 (R.pow_mem hs m), w557432 hs]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ m

private lemma v422543 {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) (φ : w703009 R) : φ.val s ≠ 0 := by
  intro h
  have := v939105 hs hs' φ
  rw [mul_inv_cancel₀ h0, v511997, h, zero_mul] at this
  exact one_ne_zero this

private lemma v959279 (s : K) : Continuous fun φ : w703009 R => φ.val s := by
  have : Continuous fun φ : w703009 R => fun s : K => φ.val s := continuous_induced_dom
  exact (continuous_apply s).comp this

end Values

section w796188
variable {y : Fin d → K} (A : v420879 k y n) {R : Subalgebra k K} {U : w166840 (w703009 R) n}

private lemma w238142 {b : Fin A.N} {T : v930162 (w703009 R) n} (hT : A.w374000 b T) {s : K} (hs : s ∈ A.ring b) :
    ∃ C : ℝ, ∀ ζ ∈ T.v202846, ‖(T.ι ζ).val s‖ ≤ C := by
  obtain ⟨Φ, hΦ, -, w668656⟩ := hT.2
  obtain ⟨C, hC⟩ := (isCompact_closedBall T.c (2 * T.r)).exists_bound_of_continuousOn
    ((v959279 (R := A.ring b) s).comp_continuousOn hΦ)
  exact ⟨C, fun ζ hζ => (w668656 ζ hζ s hs).symm ▸ hC ζ (ball_subset_closedBall hζ.1)⟩

private lemma w059439 (φ : w703009 R) : w142498 (φ.v821038 (A.w ∘ A.o)) = 1 + w142498 (φ.v821038 A.v932159) := by
  simp only [w142498, w703009.v821038, Function.comp_apply, Fin.sum_univ_succ, A.one, v511997, norm_one, one_pow, v420879.v932159]

private lemma w508207 (hR : A.w077896 R) (hB : v798222 R) (b : Fin A.N) :
    ∃ B : ℝ, ∀ φ : w703009 R, ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + w142498 (φ.v821038 A.v932159)) := by
  obtain ⟨B, hB⟩ := hB (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun _ => hR.1 _) (hR.1 _) (A.dom (A.s b)).1
  exact ⟨B, fun φ => (hB φ).trans_eq (by rw [w059439 A φ])⟩

private lemma w215063 (hR : A.w077896 R) (hU : w126579 U A.v932159 A.D) {b : Fin A.N} {T : v930162 (w703009 R) n}
    (hT : A.w374000 b T) : T.v472058 U.α (w703009.val (A.σ b) ∘ T.ι) := by
  have w289206 : A.σ b ∈ R := hR.1 (A.s b)
  have w732630 : A.σ b ≠ 0 := A.ne b
  choose C hC using fun i : Fin (n + 1) => w238142 A hT (w813481 A b (A.o i))
  obtain ⟨B, hB⟩ := w508207 A hR hU.w483221 b
  have hM : 0 < ∑ i, C i ^ 2 + 1 := by positivity
  have hB' : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have w573381 : x.val (A.σ b) ≠ 0 := v422543 w289206 (hR.2.2 b).1 w732630 x
  have hs : 0 < ‖x.val (A.σ b)‖ ^ 2 := by positivity
  have ht : 0 < 1 + w142498 (x.v821038 A.v932159) := by unfold w142498; positivity
  have w974735 : 1 + w142498 (x.v821038 A.v932159) ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
    rw [← w059439 A x]
    calc ∑ i, ‖x.v821038 (A.w ∘ A.o) i‖ ^ 2 ≤ ∑ i, ‖x.val (A.σ b)‖ ^ 2 * C i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have he : x.v821038 (A.w ∘ A.o) i = x.val (A.σ b) * x.val (A.w (A.o i) / A.σ b) := by
            rw [← v939105 w289206 (w624591 A hR b (w813481 A b (A.o i))), mul_div_cancel₀ _ w732630]; rfl
          rw [he, norm_mul, mul_pow]
          gcongr
          exact hC i ζ hζ
      _ ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_comm]; gcongr; linarith
  have w127870 : ‖x.val (A.σ b)‖ ^ 2 ≤ max B 1 * (1 + w142498 (x.v821038 A.v932159)) :=
    (hB x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
  have hα : U.α x = Real.log (1 + w142498 (x.v821038 A.v932159)) := by simp only [w166840.α, hU.proj]
  refine ⟨w573381, ?_⟩
  rw [Function.comp_apply, hα, abs_sub_le_iff]
  constructor
  · have h := Real.log_le_log ht w974735
    rw [Real.log_mul hM.ne' hs.ne'] at h
    linarith [le_max_left (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]
  · have h := Real.log_le_log hs w127870
    rw [Real.log_mul hB'.ne' ht.ne'] at h
    linarith [le_max_right (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]

private lemma w246073 {ξ : Fin n → K} {D : Fin n → Derivation k K K} (hU : w126579 U ξ D)
    {T : v930162 (w703009 R) n} (hon : T.w892331 U) {s : K} (hs : s ∈ R) :
    DifferentiableOn ℂ (w703009.val s ∘ T.ι) T.v202846 :=
  (hon.1.2.2.2.1 _ (hU.w998366 s hs)).1 T.v202846 T.ι hon.2.2

private lemma w489410 (hR : A.w077896 R) {b : Fin A.N} {T : v930162 (w703009 R) n} (hT : A.w374000 b T)
    {r : ℕ} (w : Fin r → K) {s : K} (hs0 : s ≠ 0) (w048101 : s ∈ R) (w721271 : s⁻¹ ∈ R) (hw : ∀ j, w j / s ∈ A.ring b)
    {j : Fin r} (hj : s / w j ∈ A.ring b) (hj0 : w j ≠ 0) :
    T.v472058 (fun φ => Real.log (w142498 (φ.v821038 w))) (w703009.val s ∘ T.ι) := by
  choose M hM using fun i => w238142 A hT (hw i)
  obtain ⟨M₀, w140021⟩ := w238142 A hT hj
  have w139708 : ∀ i, w i / s ∈ R := fun i => w624591 A hR b (hw i)
  have w447218 : ∀ i, w i ∈ R := fun i => by
    simpa only [div_mul_cancel₀ _ hs0] using R.mul_mem (w139708 i) w048101
  have hM1 : 0 < ∑ i, M i ^ 2 + 1 := by positivity
  have hM2 : 0 < max M₀ 1 ^ 2 := by positivity
  refine ⟨max (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have w573381 : x.val s ≠ 0 := v422543 w048101 w721271 hs0 x
  have hs : 0 < ‖x.val s‖ ^ 2 := by positivity
  have he : ∀ i, x.val (w i) = x.val (w i / s) * x.val s := fun i => by
    rw [← v939105 (w139708 i) w048101, div_mul_cancel₀ _ hs0]
  have w974735 : w142498 (x.v821038 w) ≤ (∑ i, M i ^ 2 + 1) * ‖x.val s‖ ^ 2 := by
    calc w142498 (x.v821038 w) = ∑ i, ‖x.val (w i / s)‖ ^ 2 * ‖x.val s‖ ^ 2 := by
          simp only [w142498, w703009.v821038, he, norm_mul, mul_pow]
      _ ≤ ∑ i, M i ^ 2 * ‖x.val s‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by gcongr; exact hM i ζ hζ
      _ ≤ (∑ i, M i ^ 2 + 1) * ‖x.val s‖ ^ 2 := by
          rw [← Finset.sum_mul]; gcongr; linarith
  have w127870 : ‖x.val s‖ ^ 2 ≤ max M₀ 1 ^ 2 * w142498 (x.v821038 w) := by
    have hsj : x.val s = x.val (s / w j) * x.val (w j) := by
      rw [← v939105 (w624591 A hR b hj) (w447218 j), div_mul_cancel₀ _ hj0]
    have hle : ‖x.val (w j)‖ ^ 2 ≤ w142498 (x.v821038 w) :=
      Finset.single_le_sum (f := fun i => ‖x.v821038 w i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
    rw [hsj, norm_mul, mul_pow]
    gcongr
    exact (w140021 ζ hζ).trans (le_max_left _ _)
  have hn : 0 < w142498 (x.v821038 w) := by
    by_contra h
    nlinarith [not_lt.mp h]
  refine ⟨w573381, ?_⟩
  rw [Function.comp_apply, abs_sub_le_iff]
  constructor
  · have h := Real.log_le_log hn w974735
    rw [Real.log_mul hM1.ne' hs.ne'] at h
    linarith [le_max_left (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2))]
  · have h := Real.log_le_log hs w127870
    rw [Real.log_mul hM2.ne' hn.ne'] at h
    linarith [le_max_right (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2))]

end w796188

section w376658
variable (A : w712604 k K n) {R : Subalgebra k K} {U : w166840 (w703009 R) n}

private lemma w935945 {c : ℕ} (hc : A.w650763 c) (hR : A.w077896 R) (hU : w126579 U A.v932159 A.D)
    {ω : Fin A.N → K} (hω : w538774 A c ω) (w510444 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) :
    U.w026923 (v847804 A U c ω + (c : ℝ) • U.α) := by
  have hm : ∀ b, A.σ b ^ c * ω b ∈ R := fun b => R.mul_mem (R.pow_mem (hR.1 _) c) (w510444 b).1
  refine ⟨A.N, fun b => w703009.val (A.σ b ^ c * ω b), fun b => hU.w998366 _ (hm b), fun x _ => ⟨?_, ?_⟩⟩
  · have w713276 : ∀ b, x.val (A.σ b ^ c * ω b) ≠ 0 := fun b => by
      refine v422543 (hm b) ?_ (mul_ne_zero (pow_ne_zero _ (A.ne _)) (hω b).1) x
      rw [mul_inv, ← inv_pow]
      exact R.mul_mem (R.pow_mem (hR.2.2 b).1 c) (w510444 b).2
    show 0 < ∑ b, ‖x.val (A.σ b ^ c * ω b)‖ ^ 2
    exact Finset.sum_pos' (fun b _ => by positivity)
      ⟨⟨0, w796281 A hc⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (w713276 _)) 2⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v847804, sub_add_cancel]
    rfl

private lemma w294167 {c : ℕ} (hR : A.w077896 R) (hU : w126579 U A.v932159 A.D) {ω : Fin A.N → K}
    (hω : w538774 A c ω) (w510444 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) {b : Fin A.N} {T : v930162 (w703009 R) n}
    (hT : A.w374000 b T) : T.v472058 (v847804 A U c ω) (w703009.val (ω b) ∘ T.ι) := by
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have hF : ∀ b, A.σ b ^ c * ω b ∈ R := fun b => R.mul_mem (R.pow_mem (hσ b) c) (w510444 b).1
  have hg : ∀ b', (A.σ b' / A.σ b) ^ c * (ω b' / ω b) ∈ A.ring b := fun b' => (hω b').2 b
  choose M hM using fun b' => w238142 A hT (hg b')
  obtain ⟨C₀, hC₀⟩ := w215063 A hR hU hT
  refine ⟨Real.log (∑ b', M b' ^ 2) + c * C₀, fun ζ hζ => ?_⟩
  obtain ⟨w732630, hα⟩ := hC₀ ζ hζ
  simp only [Function.comp_apply] at w732630 hα ⊢
  set x := T.ι ζ
  have w262360 : x.val (ω b) ≠ 0 := v422543 (w510444 b).1 (w510444 b).2 (hω b).1 x
  refine ⟨w262360, ?_⟩
  set t : Fin A.N → ℝ := fun b' => ‖x.val (A.σ b' ^ c * ω b')‖ ^ 2 with ht
  have hS : w142498 (x.v821038 fun b' => A.σ b' ^ c * ω b') = ∑ b', t b' := rfl
  have w802162 : t b = (‖x.val (A.σ b)‖ ^ 2) ^ c * ‖x.val (ω b)‖ ^ 2 := by
    simp only [ht, v939105 (R.pow_mem (hσ b) c) (w510444 b).1, v855644 (hσ b), norm_mul, norm_pow, mul_pow]
    rw [← pow_mul]; ring
  have w311639 : 0 < t b := by rw [w802162]; positivity
  have hle : ∀ b', t b' ≤ M b' ^ 2 * t b := by
    intro b'
    have hK : A.σ b' ^ c * ω b' = ((A.σ b' / A.σ b) ^ c * (ω b' / ω b)) * (A.σ b ^ c * ω b) := by
      have h1 : A.σ b ≠ 0 := A.ne _
      have h2 : ω b ≠ 0 := (hω b).1
      rw [div_pow]; field_simp
    have w573381 : x.val (A.σ b' ^ c * ω b') =
        x.val ((A.σ b' / A.σ b) ^ c * (ω b' / ω b)) * x.val (A.σ b ^ c * ω b) := by
      rw [hK, v939105 (w624591 A hR b (hg b')) (hF b)]
    simp only [ht, w573381, norm_mul, mul_pow]
    gcongr
    exact hM b' ζ hζ
  have w886785 : ∑ b', t b' ≤ (∑ b', M b' ^ 2) * t b := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun b' _ => hle b'
  have w228254 : t b ≤ ∑ b', t b' := Finset.single_le_sum (fun b' _ => by positivity) (Finset.mem_univ b)
  have w646646 : 0 < ∑ b', M b' ^ 2 := by
    by_contra h
    nlinarith [not_lt.mp h]
  have w502370 : Real.log (t b) ≤ Real.log (∑ b', t b') := Real.log_le_log w311639 w228254
  have w203211 : Real.log (∑ b', t b') ≤ Real.log (∑ b', M b' ^ 2) + Real.log (t b) := by
    rw [← Real.log_mul w646646.ne' w311639.ne']; exact Real.log_le_log (w311639.trans_le w228254) w886785
  have w270896 : Real.log (t b) = c * Real.log (‖x.val (A.σ b)‖ ^ 2) + Real.log (‖x.val (ω b)‖ ^ 2) := by
    rw [w802162, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨hα1, hα2⟩ := abs_le.mp hα
  have e1 := mul_le_mul_of_nonneg_left hα1 hc0
  have e2 := mul_le_mul_of_nonneg_left hα2 hc0
  unfold v847804
  rw [hS, abs_le]
  constructor <;> nlinarith

end w376658

theorem w582525 : w356250 := by
  intro _ k K _ _ _ _ n c A R U hc hR hU
  refine ⟨fun ω hω w510444 => ⟨w935945 A hc hR hU hω w510444,
    fun b T hT _ => w294167 A hR hU hω w510444 hT⟩, fun b T hT hon => ⟨fun s hs =>
    w246073 hU hon hs, fun r w s hs0 w048101 w721271 hw ⟨j, hj, hj0⟩ =>
    w489410 A hR hT w hs0 w048101 w721271 hw hj hj0⟩⟩

end w439130.w705092.Cone
