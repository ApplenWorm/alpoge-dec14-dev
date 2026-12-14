import P.M91589

noncomputable section

open Metric Set

namespace w439130.w705092.v746865
open w772194 (v506607 w142498 w685947)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

namespace v420879
variable {y : Fin d → K} (A : v420879 k y n) {R : Subalgebra k K}

private lemma w813481 (b : Fin A.N) (i : Fin A.M) : A.w i / A.σ b ∈ A.ring b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

private lemma w624591 (hR : A.w077896 R) (b : Fin A.N) : A.ring b ≤ R := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simpa only [div_eq_mul_inv, SetLike.mem_coe] using R.mul_mem (hR.1 i) (hR.2.2 b).1

private lemma w611410 (b : Fin A.N) (i : Fin n) : A.z b i ∈ A.ring b :=
  ((A.w667821 b).2.mem i).1

private lemma w069242 (b : Fin A.N) : v516291 (A.a b) (A.z b) ∈ A.ring b := Subalgebra.prod_mem _ fun i _ => A.w611410 b i

private lemma w961795 (b : Fin A.N) : v516291 (A.a b) (A.z b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ((A.w667821 b).2.mem i).2

private lemma w216914 (hR : A.w077896 R) (b : Fin A.N) : A.w569275 b ∈ R := by
  have : (v516291 (A.a b) (A.z b))⁻¹ ∈ R := by
    rw [v516291, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (hR.2.2 b).2.2.2 i
  simpa only [w569275, div_eq_mul_inv] using R.mul_mem (hR.2.2 b).2.1 this

private lemma w465452 (hR : A.w077896 R) (b : Fin A.N) : (A.w569275 b)⁻¹ ∈ R := by
  rw [w569275, inv_div]
  simpa only [div_eq_mul_inv] using R.mul_mem (A.w624591 hR b (A.w069242 b)) (hR.2.2 b).2.2.1

private lemma w480936 {c : ℕ} (hc : A.w650763 c) (b : Fin A.N) : A.w569275 b ≠ 0 := div_ne_zero (hc.2 b).1 (A.w961795 b)

private lemma w796281 {c : ℕ} (hc : A.w650763 c) : 0 < A.N := by
  obtain ⟨b, -⟩ := hc.1 ⊤ fun _ => trivial
  exact Fin.pos b

end v420879

variable [Algebra k ℂ]

section Values
variable {R : Subalgebra k K}

private lemma w557432 {s : K} (hs : s ∈ R) (φ : w703009 R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp only [w703009.val, hs, dite_true]

private lemma v511997 (φ : w703009 R) : φ.val (1 : K) = 1 := by
  rw [w557432 R.one_mem]; exact map_one (show R →ₐ[k] ℂ from φ)

private lemma v767216 (φ : w703009 R) : φ.val (0 : K) = 0 := by
  rw [w557432 R.zero_mem]; exact map_zero (show R →ₐ[k] ℂ from φ)

private lemma v939105 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : w703009 R) : φ.val (s * t) = φ.val s * φ.val t := by
  rw [w557432 (R.mul_mem hs ht), w557432 hs, w557432 ht]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma v701206 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : w703009 R) : φ.val (s - t) = φ.val s - φ.val t := by
  rw [w557432 (R.sub_mem hs ht), w557432 hs, w557432 ht]
  exact map_sub (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma v855644 {s : K} (hs : s ∈ R) (m : ℕ) (φ : w703009 R) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [w557432 (R.pow_mem hs m), w557432 hs]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ m

private lemma w427006 {ι : Type} (S : Finset ι) (f : ι → K) (hf : ∀ i ∈ S, f i ∈ R) (φ : w703009 R) :
    φ.val (∏ i ∈ S, f i) = ∏ i ∈ S, φ.val (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [v511997]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      v939105 (hf i (Finset.mem_insert_self i S)) (R.prod_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma v422543 {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) (φ : w703009 R) : φ.val s ≠ 0 := by
  intro h
  have := v939105 hs hs' φ
  rw [mul_inv_cancel₀ h0, v511997, h, zero_mul] at this
  exact one_ne_zero this

private lemma v959279 (s : K) : Continuous fun φ : w703009 R => φ.val s := by
  have : Continuous fun φ : w703009 R => fun s : K => φ.val s := continuous_induced_dom
  exact (continuous_apply s).comp this

end Values

namespace v420879
variable {y : Fin d → K} (A : v420879 k y n) {R : Subalgebra k K}

private lemma w059439 (φ : w703009 R) : w142498 (φ.v821038 (A.w ∘ A.o)) = 1 + w142498 (φ.v821038 A.v932159) := by
  simp only [w142498, w703009.v821038, Function.comp_apply, Fin.sum_univ_succ, A.one, v511997, norm_one, one_pow, v420879.v932159]

private lemma w508207 (hR : A.w077896 R) (hB : v798222 R) (b : Fin A.N) :
    ∃ B : ℝ, ∀ φ : w703009 R, ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + w142498 (φ.v821038 A.v932159)) := by
  obtain ⟨B, hB⟩ := hB (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun _ => hR.1 _) (hR.1 _) (A.dom (A.s b)).1
  exact ⟨B, fun φ => (hB φ).trans_eq (by rw [A.w059439 φ])⟩

omit [Algebra k ℂ] in
private lemma w991633 {c : ℕ} (hc : A.w650763 c) (b : Fin A.N) (t : K)
    (ht : ∀ b', (A.σ b / A.σ b') ^ c * t ∈ A.ring b') : w685947 k (fun j => A.w (A.o j) ^ c) (A.σ b ^ c * t) := by
  intro O hO
  obtain ⟨b', hb'⟩ := hc.1 O hO
  obtain ⟨j, hj⟩ := (A.dom (A.s b')).1 O hO
  refine ⟨j, ?_⟩
  have w713276 : A.σ b' ≠ 0 := A.ne b'
  have e : A.σ b ^ c * t = (A.σ b / A.σ b') ^ c * t * A.σ b' ^ c := by
    rw [div_pow, mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero c w713276)]
  rw [e, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_of_le ((O.valuation_le_one_iff _).mpr (hb' _ (ht b')))
    (pow_le_pow_left₀ zero_le hj c)

private lemma w624136 {c : ℕ} (hc : A.w650763 c) (hR : A.w077896 R) (hB : v798222 R) (b : Fin A.N) :
    ∃ C : ℝ, ∀ φ : w703009 R, ‖φ.val (A.σ b)‖ ^ (2 * c) * (1 + w142498 (φ.v821038 (A.z b))) ≤ C * (1 + w142498 (φ.v821038 A.v932159)) ^ c := by
  have hσ : A.σ b ∈ R := hR.1 _
  have hg : ∀ j, A.w (A.o j) ^ c ∈ R := fun j => pow_mem (hR.1 _) c
  have hz : ∀ i, A.z b i ∈ R := fun i => A.w624591 hR b (A.w611410 b i)
  obtain ⟨B₀, hB₀⟩ := hB (Fin (n + 1)) (fun j => A.w (A.o j) ^ c) (A.σ b ^ c) hg (pow_mem hσ c) (by
    simpa using A.w991633 hc b 1 fun b' => by
      rw [mul_one]; exact pow_mem (A.w813481 b' (A.s b)) c)
  choose B hB' using fun i => hB (Fin (n + 1)) (fun j => A.w (A.o j) ^ c) (A.σ b ^ c * A.z b i) hg
    (mul_mem (pow_mem hσ c) (hz i)) (A.w991633 hc b _ fun b' => ((hc.2 b).2.2.2 b').1 i)
  have hG : ∀ φ : w703009 R, w142498 (φ.v821038 fun j => A.w (A.o j) ^ c) ≤ (n + 1) * (1 + w142498 (φ.v821038 A.v932159)) ^ c := by
    intro φ
    rw [← A.w059439 φ]
    have h1 : ∀ j, ‖φ.v821038 (fun j => A.w (A.o j) ^ c) j‖ ^ 2 ≤ w142498 (φ.v821038 (A.w ∘ A.o)) ^ c := fun j => by
      have := Finset.single_le_sum (f := fun i => ‖φ.v821038 (A.w ∘ A.o) i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ j)
      simp only [w703009.v821038, Function.comp_apply] at this ⊢
      rw [v855644 (hR.1 _), norm_pow, ← pow_mul, mul_comm c 2, pow_mul]
      exact pow_le_pow_left₀ (by positivity) this c
    calc w142498 _ ≤ ∑ _j : Fin (n + 1), w142498 (φ.v821038 (A.w ∘ A.o)) ^ c := Finset.sum_le_sum fun j _ => h1 j
      _ = _ := by simp
  refine ⟨(|B₀| + ∑ i, |B i|) * (n + 1), fun φ => ?_⟩
  have w736210 : 0 ≤ w142498 (φ.v821038 fun j => A.w (A.o j) ^ c) := Finset.sum_nonneg fun _ _ => by positivity
  have e0 : ‖φ.val (A.σ b)‖ ^ (2 * c) = ‖φ.val (A.σ b ^ c)‖ ^ 2 := by
    rw [v855644 hσ, norm_pow, ← pow_mul, mul_comm]
  have e1 : ∀ i, ‖φ.val (A.σ b)‖ ^ (2 * c) * ‖φ.v821038 (A.z b) i‖ ^ 2 = ‖φ.val (A.σ b ^ c * A.z b i)‖ ^ 2 := by
    intro i
    rw [v939105 (pow_mem hσ c) (hz i), v855644 hσ, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm c 2]
    rfl
  calc ‖φ.val (A.σ b)‖ ^ (2 * c) * (1 + w142498 (φ.v821038 (A.z b)))
      = ‖φ.val (A.σ b ^ c)‖ ^ 2 + ∑ i, ‖φ.val (A.σ b ^ c * A.z b i)‖ ^ 2 := by
        rw [mul_add, mul_one, w142498, Finset.mul_sum]; simp only [e1]; rw [e0]
    _ ≤ B₀ * w142498 (φ.v821038 fun j => A.w (A.o j) ^ c) + ∑ i, B i * w142498 (φ.v821038 fun j => A.w (A.o j) ^ c) :=
        add_le_add (hB₀ φ) (Finset.sum_le_sum fun i _ => hB' i φ)
    _ ≤ (|B₀| + ∑ i, |B i|) * w142498 (φ.v821038 fun j => A.w (A.o j) ^ c) := by
        rw [add_mul, Finset.sum_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) w736210)
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_abs_self _) w736210)
    _ ≤ (|B₀| + ∑ i, |B i|) * ((n + 1) * (1 + w142498 (φ.v821038 A.v932159)) ^ c) :=
        mul_le_mul_of_nonneg_left (hG φ) (by positivity)
    _ = _ := by ring

private lemma w374000.v885381 {b : Fin A.N} {T : v930162 (w703009 R) n}
    (hT : A.w374000 b T) {s : K} (hs : s ∈ A.ring b) :
    ∃ C : ℝ, ∀ ζ ∈ T.v202846, ‖(T.ι ζ).val s‖ ≤ C := by
  obtain ⟨Φ, hΦ, -, w668656⟩ := hT.2
  obtain ⟨C, hC⟩ := (isCompact_closedBall T.c (2 * T.r)).exists_bound_of_continuousOn
    ((v959279 (R := A.ring b) s).comp_continuousOn hΦ)
  exact ⟨C, fun ζ hζ => (w668656 ζ hζ s hs).symm ▸ hC ζ (ball_subset_closedBall hζ.1)⟩

variable {U : w166840 (w703009 R) n}

private lemma w321926 {c : ℕ} (hc : A.w650763 c) (hR : A.w077896 R) (hU : w126579 U A.v932159 A.D) :
    U.w026923 (A.v668546 U c + (c : ℝ) • U.α) := by
  have hm : ∀ b, A.σ b ^ c * A.w569275 b ∈ R := fun b => R.mul_mem (R.pow_mem (hR.1 _) c) (A.w216914 hR b)
  refine ⟨A.N, fun b => w703009.val (A.σ b ^ c * A.w569275 b), fun b => hU.w998366 _ (hm b), fun x _ => ⟨?_, ?_⟩⟩
  · have w713276 : ∀ b, x.val (A.σ b ^ c * A.w569275 b) ≠ 0 := fun b => by
      refine v422543 (hm b) ?_ (mul_ne_zero (pow_ne_zero _ (A.ne _)) (A.w480936 hc b)) x
      rw [mul_inv, ← inv_pow]
      exact R.mul_mem (R.pow_mem (hR.2.2 b).1 c) (A.w465452 hR b)
    show 0 < ∑ b, ‖x.val (A.σ b ^ c * A.w569275 b)‖ ^ 2
    exact Finset.sum_pos' (fun b _ => by positivity)
      ⟨⟨0, A.w796281 hc⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (w713276 _)) 2⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v420879.v668546, sub_add_cancel]
    rfl

private lemma w215063 (hR : A.w077896 R) (hU : w126579 U A.v932159 A.D) {b : Fin A.N} {T : v930162 (w703009 R) n}
    (hT : A.w374000 b T) : T.v472058 U.α (w703009.val (A.σ b) ∘ T.ι) := by
  have w289206 : A.σ b ∈ R := hR.1 (A.s b)
  have w732630 : A.σ b ≠ 0 := A.ne b
  choose C hC using fun i : Fin (n + 1) => w374000.v885381 A hT (A.w813481 b (A.o i))
  obtain ⟨B, hB⟩ := A.w508207 hR hU.w483221 b
  have hM : 0 < ∑ i, C i ^ 2 + 1 := by positivity
  have hB' : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have w573381 : x.val (A.σ b) ≠ 0 := v422543 w289206 (hR.2.2 b).1 w732630 x
  have hs : 0 < ‖x.val (A.σ b)‖ ^ 2 := by positivity
  have ht : 0 < 1 + w142498 (x.v821038 A.v932159) := by unfold w142498; positivity
  have w974735 : 1 + w142498 (x.v821038 A.v932159) ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
    rw [← A.w059439 x]
    calc ∑ i, ‖x.v821038 (A.w ∘ A.o) i‖ ^ 2 ≤ ∑ i, ‖x.val (A.σ b)‖ ^ 2 * C i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have he : x.v821038 (A.w ∘ A.o) i = x.val (A.σ b) * x.val (A.w (A.o i) / A.σ b) := by
            rw [← v939105 w289206 (A.w624591 hR b (A.w813481 b (A.o i))), mul_div_cancel₀ _ w732630]; rfl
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

private lemma w440133 (hy : Function.Injective y) (hR : A.w077896 R) {b : Fin A.N} {T : v930162 (w703009 R) n} (hT : A.w374000 b T) :
    T.w746258 (w703009.v821038 y) (A.a b) := by
  obtain ⟨Φ, hΦ, w027037, w668656⟩ := hT.2
  obtain ⟨l, hl, hq, hg, hg'⟩ := (A.w667821 b).2.monomial
  set q : Fin d → K := fun j => y j / y l
  set m : K := ∏ i, A.z b i ^ A.a b i
  have w255358 : ∀ j, q j ∈ A.ring b := hq
  have hgm : w938749 q / m ∈ A.ring b := hg
  have w271825 : m / w938749 q ∈ A.ring b := hg'
  have w944736 : m ∈ A.ring b := prod_mem fun i _ => pow_mem (A.w611410 b i) _
  have w939040 : w938749 q ∈ A.ring b := prod_mem fun i _ => prod_mem fun j _ => sub_mem (w255358 i) (w255358 j)
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ((A.w667821 b).2.mem i).2
  have hg0 : w938749 q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hy ((div_left_inj' hl).mp h)).symm
  have hK := isCompact_closedBall T.c (2 * T.r)
  have hcont : ∀ s : K, ContinuousOn (fun ζ => (Φ ζ).val s) (closedBall T.c (2 * T.r)) :=
    fun s => (v959279 s).comp_continuousOn hΦ
  have hY : ContinuousOn (fun ζ => (Φ ζ).v821038 q) (closedBall T.c (2 * T.r)) :=
    continuousOn_pi.mpr fun j => hcont (q j)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hY
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (hcont (w938749 q / m))
  obtain ⟨C₃, w512983⟩ := hK.exists_bound_of_continuousOn (hcont (m / w938749 q))
  refine ⟨l, fun ζ => (Φ ζ).v821038 q, max C₁ (max C₂ C₃), hY.mono ball_subset_closedBall, fun ζ hζ => ?_,
    fun ζ hζ => ?_⟩
  · funext j
    rw [Pi.smul_apply, smul_eq_mul]
    show (T.ι ζ).val (y j) = (T.ι ζ).val (y l) * (Φ ζ).val (q j)
    rw [← w668656 ζ hζ (q j) (w255358 j), ← v939105 (hR.2.1 l).1 (A.w624591 hR b (w255358 j)), mul_div_cancel₀ _ hl]
  have hζ' := ball_subset_closedBall hζ
  have hm : ∏ i, ζ i ^ A.a b i = (Φ ζ).val m := by
    rw [w427006 _ _ fun i _ => pow_mem (A.w611410 b i) _]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [v855644 (A.w611410 b i), ← congrFun (w027037 ζ hζ') i]; rfl
  have w328243 : w938749 ((Φ ζ).v821038 q) = (Φ ζ).val (w938749 q) := by
    unfold w938749
    rw [w427006 _ _ fun i _ => prod_mem fun j _ => sub_mem (w255358 i) (w255358 j)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [w427006 _ _ fun j _ => sub_mem (w255358 i) (w255358 j)]
    exact Finset.prod_congr rfl fun j _ => (v701206 (w255358 i) (w255358 j) _).symm
  have e₁ : (Φ ζ).val (w938749 q) = (Φ ζ).val (w938749 q / m) * (Φ ζ).val m := by
    rw [← v939105 hgm w944736, div_mul_cancel₀ _ hm0]
  have e₂ : (Φ ζ).val m = (Φ ζ).val (m / w938749 q) * (Φ ζ).val (w938749 q) := by
    rw [← v939105 w271825 w939040, div_mul_cancel₀ _ hg0]
  refine ⟨(hC₁ ζ hζ').trans (le_max_left _ _), ?_, ?_⟩
  · rw [hm, w328243, e₂, norm_mul]
    exact mul_le_mul_of_nonneg_right ((w512983 ζ hζ').trans ((le_max_right _ _).trans (le_max_right _ _)))
      (norm_nonneg _)
  · rw [hm, w328243, e₁, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC₂ ζ hζ').trans ((le_max_left _ _).trans (le_max_right _ _)))
      (norm_nonneg _)

private lemma w034410 {c : ℕ} (hc : A.w650763 c) (hR : A.w077896 R) (hU : w126579 U A.v932159 A.D) {b : Fin A.N}
    {T : v930162 (w703009 R) n} (hT : A.w374000 b T) (hon : T.w892331 U) :
    T.v472058 (A.v668546 U c) fun ζ => T.J (T.ι ζ) / v516291 (A.a b) ζ := by
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have hF : ∀ b, A.σ b ^ c * A.w569275 b ∈ R := fun b => R.mul_mem (R.pow_mem (hσ b) c) (A.w216914 hR b)
  have hg : ∀ b', (A.σ b' / A.σ b) ^ c * (A.w569275 b' / A.w569275 b) ∈ A.ring b := fun b' => ((hc.2 b').2.2.2 b).2.2
  choose M hM using fun b' => w374000.v885381 A hT (hg b')
  obtain ⟨C₀, hC₀⟩ := A.w215063 hR hU hT
  refine ⟨Real.log (∑ b', M b' ^ 2) + c * C₀, fun ζ hζ => ?_⟩
  obtain ⟨w535796, hpx⟩ := hon.2.2.2.2 ζ hζ
  obtain ⟨w732630, hα⟩ := hC₀ ζ hζ
  simp only [Function.comp_apply] at w732630 hα ⊢
  set x := T.ι ζ
  obtain ⟨hp, w513829⟩ := hT.1 x w535796
  have w138407 : v516291 (A.a b) ζ = x.val (v516291 (A.a b) (A.z b)) := by
    rw [← hpx, hp]; unfold v516291
    rw [w427006 _ _ fun i _ => A.w624591 hR b (A.w611410 b i)]; rfl
  have hvol : x.val (A.w907786 b) = x.val (A.w569275 b) * x.val (v516291 (A.a b) (A.z b)) := by
    rw [← v939105 (A.w216914 hR b) (A.w624591 hR b (A.w069242 b))]
    congr 1; unfold w569275; field_simp [A.w961795 b]
  have w034129 : x.val (A.w907786 b) ≠ 0 := v422543 (hR.2.2 b).2.1 (hR.2.2 b).2.2.1 (hc.2 b).1 x
  have w262360 : x.val (A.w569275 b) ≠ 0 :=
    v422543 (A.w216914 hR b) (A.w465452 hR b) (A.w480936 hc b) x
  have hw0 : x.val (v516291 (A.a b) (A.z b)) ≠ 0 := right_ne_zero_of_mul (hvol ▸ w034129)
  have hq : T.J x / v516291 (A.a b) ζ = x.val (A.w569275 b) := by
    rw [w513829, w138407, hvol, mul_div_assoc, div_self hw0, mul_one]
  rw [hq]
  refine ⟨w262360, ?_⟩
  set t : Fin A.N → ℝ := fun b' => ‖x.val (A.σ b' ^ c * A.w569275 b')‖ ^ 2 with ht
  have hS : w142498 (x.v821038 fun b' => A.σ b' ^ c * A.w569275 b') = ∑ b', t b' := rfl
  have w802162 : t b = (‖x.val (A.σ b)‖ ^ 2) ^ c * ‖x.val (A.w569275 b)‖ ^ 2 := by
    simp only [ht, v939105 (R.pow_mem (hσ b) c) (A.w216914 hR b), v855644 (hσ b), norm_mul, norm_pow, mul_pow]
    rw [← pow_mul]; ring
  have w311639 : 0 < t b := by rw [w802162]; positivity
  have hle : ∀ b', t b' ≤ M b' ^ 2 * t b := by
    intro b'
    have hK : A.σ b' ^ c * A.w569275 b' = ((A.σ b' / A.σ b) ^ c * (A.w569275 b' / A.w569275 b)) * (A.σ b ^ c * A.w569275 b) := by
      have h1 : A.σ b ≠ 0 := A.ne _
      have h2 := A.w480936 hc b
      rw [div_pow]; field_simp
    have w573381 : x.val (A.σ b' ^ c * A.w569275 b') =
        x.val ((A.σ b' / A.σ b) ^ c * (A.w569275 b' / A.w569275 b)) * x.val (A.σ b ^ c * A.w569275 b) := by
      rw [hK, v939105 (A.w624591 hR b (hg b')) (hF b)]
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
  have w270896 : Real.log (t b) = c * Real.log (‖x.val (A.σ b)‖ ^ 2) + Real.log (‖x.val (A.w569275 b)‖ ^ 2) := by
    rw [w802162, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨hα1, hα2⟩ := abs_le.mp hα
  have e1 := mul_le_mul_of_nonneg_left hα1 hc0
  have e2 := mul_le_mul_of_nonneg_left hα2 hc0
  unfold v420879.v668546
  rw [hS]
  rw [abs_le]; constructor <;> nlinarith

private lemma w584610 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma w411174 {U : w166840 (w703009 R) n} (hU : w126579 U A.v932159 A.D) (c : ℕ) (x : w703009 R) :
    Real.exp (c * U.α x) = (1 + w142498 (x.v821038 A.v932159)) ^ c := by
  rw [Real.exp_nat_mul, w166840.α, hU.proj, Real.exp_log (by linarith [w584610 (x.v821038 A.v932159)])]

private lemma w458092 {c : ℕ} (hc : A.w650763 c) (hR : A.w077896 R) (hU : w126579 U A.v932159 A.D) {b : Fin A.N}
    {T : v930162 (w703009 R) n} (hT : A.w374000 b T) : ∃ C : ℝ, ∀ x ∈ T.V.Ω,
      ‖x.val (A.σ b)‖ ^ (2 * c) * (1 + w142498 (T.V.p x)) ≤ C * Real.exp (c * U.α x) := by
  obtain ⟨C, hC⟩ := A.w624136 hc hR hU.w483221 b
  refine ⟨C, fun x hx => ?_⟩
  rw [(hT.1 x hx).1, A.w411174 hU]
  exact hC x

private lemma w774937 {c : ℕ} (hc : A.w650763 c) (hR : A.w077896 R) (hU : w126579 U A.v932159 A.D) {b b' : Fin A.N}
    {T T' : v930162 (w703009 R) n} (hT : A.w374000 b T) (hT' : A.w374000 b' T') (w434639 : T'.w892331 U) :
    ∃ C : ℝ, ∀ ζ ∈ T'.v202846, ∀ x ∈ T.V.Ω, x = T'.ι ζ →
      ‖x.val (A.σ b)‖ ^ (2 * c) * ‖T'.J x‖ ^ 2 ≤ C * Real.exp (c * U.α x) * ‖T.J x‖ ^ 2 := by
  have hmem := ((hc.2 b).2.2.2 b').2.1
  obtain ⟨C, hC⟩ := w374000.v885381 A hT' hmem
  obtain ⟨B, hB⟩ := A.w508207 hR hU.w483221 b'
  refine ⟨C ^ 2 * B ^ c, fun ζ hζ x hx w858085 => ?_⟩
  have hx' : x ∈ T'.V.Ω := by rw [w858085]; exact (w434639.2.2.2.2 ζ hζ).1
  rw [(hT.1 x hx).2, (hT'.1 x hx').2, A.w411174 hU]
  set g := (A.σ b / A.σ b') ^ c * (A.w907786 b' / A.w907786 b)
  have hg : g ∈ R := A.w624591 hR b' hmem
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have w573381 : ∀ b, A.w907786 b ∈ R := fun b => (hR.2.2 b).2.1
  have hK : A.σ b ^ c * A.w907786 b' = g * A.σ b' ^ c * A.w907786 b := by
    have h1 : A.σ b' ≠ 0 := A.ne _
    have h2 : A.w907786 b ≠ 0 := (hc.2 b).1
    simp only [g, div_pow]; field_simp
  have w107972 : x.val (A.σ b) ^ c * x.val (A.w907786 b') = x.val g * x.val (A.σ b') ^ c * x.val (A.w907786 b) := by
    rw [← v855644 (hσ b), ← v939105 (R.pow_mem (hσ b) c) (w573381 b'), hK,
      v939105 (R.mul_mem hg (R.pow_mem (hσ b') c)) (w573381 b), v939105 hg (R.pow_mem (hσ b') c), v855644 (hσ b')]
  have w822889 : ‖x.val g‖ ≤ C := by rw [w858085]; exact hC ζ hζ
  have hn := congrArg (fun z => ‖z‖ ^ 2) w107972
  simp only [norm_mul, norm_pow, mul_pow] at hn
  have hB' := hB x
  have hB0 : 0 ≤ B := by
    by_contra h
    have : B * (1 + w142498 (x.v821038 A.v932159)) < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by linarith [w584610 (x.v821038 A.v932159)])
    linarith [sq_nonneg ‖x.val (A.σ b')‖]
  calc ‖x.val (A.σ b)‖ ^ (2 * c) * ‖x.val (A.w907786 b')‖ ^ 2
      = ‖x.val g‖ ^ 2 * (‖x.val (A.σ b')‖ ^ 2) ^ c * ‖x.val (A.w907786 b)‖ ^ 2 := by
        have e1 : ‖x.val (A.σ b)‖ ^ (2 * c) = (‖x.val (A.σ b)‖ ^ c) ^ 2 := by rw [← pow_mul, mul_comm]
        have e2 : (‖x.val (A.σ b')‖ ^ 2) ^ c = (‖x.val (A.σ b')‖ ^ c) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        rw [e1, e2]; exact hn
    _ ≤ C ^ 2 * (B * (1 + w142498 (x.v821038 A.v932159))) ^ c * ‖x.val (A.w907786 b)‖ ^ 2 := by
        gcongr
    _ = C ^ 2 * B ^ c * (1 + w142498 (x.v821038 A.v932159)) ^ c * ‖x.val (A.w907786 b)‖ ^ 2 := by rw [mul_pow]; ring

end v420879

private lemma w953262 {y : Fin (d + 2) → K} (A : v420879 k y n) {R : Subalgebra k K} {U : w166840 (w703009 R) n}
    (hy : Function.Injective y) (h0 : y 0 = 0) (h1 : y 1 = 1) (hR : A.w077896 R) (hU : w126579 U A.v932159 A.D) :
    U.w919787 (w703009.v821038 y) := by
  refine ⟨continuous_pi fun i => v959279 (y i), fun φ => ⟨fun i j hij => ?_, ?_, ?_⟩,
    fun i => hU.w998366 _ (hR.2.1 i).1⟩
  · by_contra h
    refine v422543 (R.sub_mem (hR.2.1 i).1 (hR.2.1 j).1) ((hR.2.1 i).2 j) (sub_ne_zero.2 (hy.ne h)) φ ?_
    rw [v701206 (hR.2.1 i).1 (hR.2.1 j).1]
    exact sub_eq_zero.2 hij
  · show φ.val (y 0) = 0
    rw [h0, v767216]
  · show φ.val (y 1) = 1
    rw [h1, v511997]

theorem w987374 : w920481 := by
  intro k K _ _ _ _ n d c y A R U hy h0 h1 hc hR hU
  refine ⟨w953262 A hy h0 h1 hR hU, fun N b T hcov hT => ⟨hcov, A.w321926 hc hR hU,
    fun γ => (hU.w998366 _ (hR.1 (A.s (b γ)))).1, fun γ => A.w215063 hR hU (hT γ),
    fun γ => A.w440133 hy hR (hT γ), fun γ => A.w034410 hc hR hU (hT γ) (hcov.1 γ),
    fun γ => A.w458092 hc hR hU (hT γ), fun γ γ' => A.w774937 hc hR hU (hT γ) (hT γ') (hcov.1 γ')⟩⟩

end w439130.w705092.v746865
