module

public import P.M41801

@[expose] public section

open Finset Filter Topology

namespace w357961

open w043413

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

variable {O : w724855} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem w451035.w725465 (hT : Integral T) (h : v949032 S T) : w451035 O S T := by
  obtain ⟨H, hH⟩ := h.w097677
  have := hH.v207317
  refine w451035.w520727 hT (H + v596482 S) fun η hη =>
    (w724855.w826954 O 0).mono fun C _ n hn θ => ?_
  have := w271042 S
  refine (((hH.w857491 n).mono ((w205747 (by linarith) n).trans
    (Real.exp_le_exp.2 (by nlinarith)))).w414408 (fun x => ?_) θ).mono (Real.exp_pos _).le
    (Real.one_le_exp (mul_nonneg hη.le hn)) le_rfl
  exact (w995144 _ x).trans ((w986462 n S).trans (Real.exp_le_exp.2 (by nlinarith)))

protected theorem w451035.trans (hU : Integral U) (h : w451035 O S T) (h' : w451035 O T U) : w451035 O S U := by
  obtain ⟨r, -, h'⟩ := h'.approx
  set b := (Fintype.card (∀ v, Y v) : ℝ)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  refine w451035.w520727 hU (b + r) fun η hη => ?_
  set K := 2 + η + b with w243701
  have hK : (1 : ℝ) ≤ K := by linarith
  refine ((w724855.w855058.w267601 (h _ (half_pos hη)) hK).v873474
    (w724855.w855058.w267601 (h' _ (half_pos hη)) hK)).mono fun C hC n ⟨⟨w379275, hA⟩, _, hB⟩ θ => ?_
  obtain ⟨J, w513829, A, e, W, hW⟩ := hA θ
  have hn : (1 : ℝ) ≤ n := by nlinarith
  have key := w118812.v011456 (θ := θ) (S := w857491 n S) (c := fun j => ((2 : ℝ) ^ e j)⁻¹)
    (S' := fun j => w780338 (A j) (w857491 n T)) (W := W)
    (fun x => by simpa only [div_eq_inv_mul] using hW x) fun j =>
    (hB (2 ^ e j)⁻¹).w780338 (A j) (Real.one_le_exp (mul_nonneg hb n.cast_nonneg))
      (by rw [w038163, Nat.cast_pow]; exact w205747 hb n) (Real.exp_pos _).le
  rw [Fintype.card_fin] at key
  refine key.mono ?_ ((mul_le_mul_of_nonneg_right w513829 (Real.exp_pos _).le).trans_eq ?_)
    (by rw [← Real.exp_add, add_mul])
  · have w042049 : (η + b) * n ≤ (η + b) * (C * n) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hC) (by linarith)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right w513829 (by positivity))).trans ?_
    simp only [← Real.exp_add, neg_mul]
    convert w412451 (a := K * C * n) (a' := K * C * n - η / 2 * n - b * n) (b := C * n)
      (by nlinarith) (by nlinarith) using 3
    ring
  · rw [← Real.exp_add]; congr 1; ring

theorem w451035.v391426 (h : w451035 O S T) (c : ℚ) : w451035 O (c • S) T := by
  intro η hη
  obtain ⟨n₀, hn₀, h⟩ := h η hη
  refine ⟨n₀, hn₀, fun C hC n hn θ => ?_⟩
  obtain ⟨J, w513829, A, e, W, hW⟩ := h C hC n hn (θ * c ^ n)
  refine ⟨J, w513829, A, e, W, fun x => ?_⟩
  have hx : (w857491 n (c • S) x : ℝ) = (c : ℝ) ^ n * w857491 n S x := by
    simp [w857491, Finset.prod_mul_distrib]
  rw [hx, ← mul_assoc]
  exact hW x

theorem w451035.w448415 (hU : Integral U) (h : v949032 S T) (h' : w451035 O T U) : w451035 O S U := by
  obtain ⟨q, hq, w679150⟩ := w078311 T
  have hT := v949032.smul ((q : ℚ)⁻¹) ((q : ℚ) • T)
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.2 hq.ne')] at hT
  exact (w451035.w725465 w679150 (h.trans hT)).trans hU (h'.v391426 q)

theorem w451035.w551437 (hU : Integral U) (h : w451035 O S T) (h' : v949032 T U) : w451035 O S U := by
  exact h.trans hU (w451035.w725465 hU h')

protected theorem w451035.w595371 (U : (∀ v, Z v) → ℚ) (hU : Integral U) (h : w451035 O S T) :
    w451035 O (w595371 S U) (w595371 T U) := by
  intro η hη
  refine (w724855.w855058.w267601 (h η hη) (le_add_of_nonneg_right (w271042 U))).mono
    fun C hC n ⟨_, hA⟩ θ => ?_
  obtain ⟨J, w513829, hA⟩ := hA θ
  refine ⟨J, w513829, ((hA.w595371 (hU.w857491 n) fun z => (w995144 _ z).trans (w986462 n U)).rename
    (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) (fun _ => Equiv.arrowProdEquivProdArrow _ _ _)
    (w037212 n S U) (w037212 n T U)).mono ?_⟩
  rw [← Real.exp_add]
  have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left n.cast_nonneg hC) (w271042 U)
  exact Real.exp_le_exp.2 (by nlinarith)

protected theorem w451035.push [Fintype V'] [DecidableEq V'] (f : V → V') (h : w451035 O S T) :
    w451035 O (push f S) (push f T) := by
  intro η hη
  refine w724855.w855058.mono (h η hη) fun C _ n hA θ => ?_
  obtain ⟨J, w513829, hA⟩ := hA θ
  exact ⟨J, w513829, (hA.push f).rename (fun _ => Equiv.piComm fun (_ : Fin n) v => X v)
    (fun _ => Equiv.piComm fun (_ : Fin n) v => Y v) (fun _ => rfl) fun _ => rfl⟩

protected theorem w451035.w857491 (h : w451035 O S T) (k : ℕ) : w451035 O (w857491 k S) (w857491 k T) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact w451035.w725465 (fun x => ⟨1, by simp [w857491]⟩) ⟨fun _ _ _ => 1, fun x => by simp [w488702, w857491]⟩
  intro η hη
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine w724855.w855058.mono (w724855.w855058.v563462 (h (η / k) (div_pos hη (by linarith))) le_rfl)
    fun C hC n ⟨_, hA⟩ θ => ?_
  obtain ⟨J, w513829, hA⟩ := hA (n * k) (by push_cast; nlinarith) θ
  refine ⟨J, w513829.trans_eq (by rw [Nat.cast_mul]; congr 1; field_simp), (hA.rename
    (fun _ => v208223 n k _) (fun _ => v208223 n k _) (w798291 n k S)
    (w798291 n k T)).mono ?_⟩
  refine Real.exp_le_exp.2 ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left w578897 (mul_nonneg (zero_le_one.trans hC) n.cast_nonneg)]

private theorem w546032 {l m r : ℕ} {acc J H : ℝ} {T : (∀ v, Y v) → ℚ}
    (h : ∀ θ, w118812 θ acc J H (w857491 l (w857491 m S)) T) (θ : ℝ) :
    w118812 θ ((Fintype.card (∀ v, X v) : ℝ) ^ r * acc) ((Fintype.card (∀ v, X v) : ℝ) ^ r * J) H
      (w857491 (l * m + r) S) T := by
  classical
  obtain ⟨g₀, g₁, hg⟩ := w979757 l m r S
  refine (w118812.v011456 (W := 0) (acc := 0)
    (c := fun k : ∀ v, Fin r → X v => θ * w857491 r S k)
    (S' := fun k x => (∏ v, ((if k v = g₀ v (x v) then 1 else 0 : SignType) : ℚ)) *
      w857491 l (w857491 m S) fun v => g₁ v (x v))
    (fun x => by
      rw [hg x, Fintype.sum_eq_single (fun v => g₀ v (x v))]
      · simp [mul_assoc]
      · intro k hk
        have : ¬ ∀ v, k v = g₀ v (x v) := fun h => hk (funext h)
        simp [apply_ite (fun s : SignType => (s : ℚ)), Fintype.prod_boole, this])
    fun k => (h (θ * w857491 r S k)).v121055 (fun v y => if k v = g₀ v y then 1 else 0) g₁ fun _ => rfl).mono
    (by rw [w038163, Nat.cast_pow, zero_add]) (by rw [w038163, Nat.cast_pow]) le_rfl

theorem w451035.w467303 (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      w451035 O (w857491 m S) (w595371 (w472680 (A := Fin J) univ) (w857491 m T))) : w451035 O S T := by
  have w239942 : 1 ≤ v596482 T := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
    obtain ⟨k, hk⟩ := hT y
    refine (w995144 T y).trans' ?_
    rw [hk] at hy ⊢
    exact_mod_cast Int.one_le_abs (by rintro rfl; simp at hy)
  refine w451035.w520727 hT (v596482 T) fun η hη => ?_
  have w368860 : 0 < η / 3 := by linarith
  obtain ⟨m, J₀, hm, hJ₀, hle⟩ := h _ w368860
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set c := (Fintype.card (∀ v, X v) : ℝ)
  refine (((w724855.w855058.v563462 (hle _ w368860) (by linarith : (1 : ℝ) ≤ 4 * m)).v873474
    (w724855.w826954 O ((c + 1) ^ m))).v873474 (w724855.w826954 O ((c + 1) ^ m / (η / 3)))).mono
    fun C hC n ⟨⟨⟨w379275, hA⟩, hN1⟩, hN2⟩ θ => ?_
  obtain ⟨l, r, hn, hr⟩ : ∃ l r, l * m + r = n ∧ r < m :=
    ⟨_, _, Nat.div_add_mod' n m, Nat.mod_lt n hm⟩
  have hnn : (n : ℝ) = l * m + r := by rw [← hn]; push_cast; ring
  rw [hnn] at w379275 hN1 hN2
  have hrR : (r : ℝ) + 1 ≤ m := by exact_mod_cast hr
  have hl : (1 : ℝ) ≤ l := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp at w379275; nlinarith
    · exact_mod_cast hl
  have hlm : (l : ℝ) * m + r ≤ 2 * l * m := by nlinarith
  have w427559 : (0 : ℝ) ≤ l * m := by positivity
  have w683382 : ∀ θ, w118812 θ (Real.exp (-(4 * m * C) * l))
      (Real.exp (η / 3 * n) * Real.exp (η / 3 * n)) (Real.exp (v596482 T * n)) (w857491 l (w857491 m S))
      (w857491 n T) := fun θ => by
    obtain ⟨J₁, hJ₁, hB⟩ := hA l (by rw [hnn]; nlinarith) θ
    have hB' := hB.rename (T' := w595371 (w857491 l (w472680 (A := Fin J₀) univ)) (w857491 l (w857491 m T)))
      (fun _ => id)
      (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl)
      fun y => by simp only [w037212, Equiv.apply_symm_apply]
    rw [w581390] at hB'
    have hH : 1 ≤ v596482 (w857491 l (w857491 m T)) := by
      rw [w272604, w272604]; exact one_le_pow₀ (one_le_pow₀ w239942)
    refine ((hB'.w108182 hH le_rfl).right ((w019502 T l m).2.w214213
      (w476846.w423846 hT h0 (w995144 T) (Nat.le.intro hn)))).mono le_rfl ?_ ?_
    · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      refine mul_le_mul (hJ₁.trans (Real.exp_le_exp.2 (by
        rw [hnn]; exact mul_le_mul_of_nonneg_left (by nlinarith) w368860.le)))
        ((pow_le_pow_left₀ J₀.cast_nonneg hJ₀ l).trans ?_) (by positivity) (by positivity)
      rw [← Real.exp_nat_mul, hnn]
      exact Real.exp_le_exp.2 (by nlinarith)
    · rw [w272604, w272604, ← pow_mul, ← pow_add, mul_comm m l, Nat.add_sub_of_le (Nat.le.intro hn)]
      exact w205747 (w271042 T) n
  subst hn
  have w652731 : c ^ r ≤ (c + 1) ^ m :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) r).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hr.le)
  have hN : (c + 1) ^ m ≤ η / 3 * ((l * m + r : ℕ) : ℝ) :=
    ((div_le_iff₀ w368860).1 hN2).trans_eq (by rw [hnn]; ring)
  refine (w546032 w683382 θ).mono ?_ ((mul_le_mul_of_nonneg_right (w652731.trans
    (hN.trans (w604309 _))) (by positivity)).trans_eq ?_) le_rfl
  · refine (mul_le_mul_of_nonneg_right (w652731.trans (hN1.trans (w604309 _)))
      (Real.exp_pos _).le).trans ?_
    have := mul_le_mul_of_nonneg_left hlm (by linarith : (0 : ℝ) ≤ 1 + C)
    rw [← Real.exp_add, hnn]
    exact Real.exp_le_exp.2 (by nlinarith [le_mul_of_one_le_left w427559 hC])
  · rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem v412880.v974137.le {P : Type} {F : v412880 P} (hF : F.v974137 O) (hT : Integral T) (h0 : T ≠ 0)
    (h : w451035 O S T) (hS : Integral S) (hS0 : S ≠ 0) (y : V → P) :
    F.val (w156992 S y) ≤ F.val (w156992 T y) := by
  exact hF S T y hS hT hS0 h0 h

end w357961
