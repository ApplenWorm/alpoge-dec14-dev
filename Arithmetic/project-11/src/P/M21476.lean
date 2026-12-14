import P.M20233
import P.M61080
import P.M94190

noncomputable section

namespace w403962.w897473

open NumberField Polynomial Module w357961 w357961.w560388.w846893
open w357961.w080701 (w702044)

section
variable {F : Type} [Field F] [NumberField F]

def w699150 (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((w112503 P e : 𝓞 F) : F)
    ≤ B

private theorem w699150.v479103 {P : (𝓞 F)[X][X]} {B : ℝ} (h : w699150 P B) :
    0 ≤ B :=
  (w315641 _).trans (h (0, 0))

private theorem w035782 {c : 𝓞 F} {B : ℝ} (n : ℕ) (h : house (c : F) ≤ B) :
    house ((c * n : 𝓞 F) : F) ≤ n * B := by
  refine (w882271 _ _).trans ?_
  rw [show ((n : 𝓞 F) : F) = n by simp, w773364, mul_comm]
  gcongr

private theorem w294713 {i A : ℕ} {B : ℝ} (hB : 0 ≤ B) (f : ℕ × ℕ → 𝓞 F)
    (h0 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, A < x.1 → f x = 0)
    (hf : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, house ((f x : 𝓞 F) : F) ≤ B) :
    house ((∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, f x : 𝓞 F) : F) ≤ (A + 1) * B := by
  rw [← Finset.sum_filter_of_ne (p := fun x => x.1 ≤ A) fun x hx h => not_lt.1 (mt (h0 x hx) h)]
  refine (w605448 _ _ fun x hx => hf x (Finset.mem_filter.1 hx).1).trans ?_
  gcongr
  have : ((Finset.HasAntidiagonal.antidiagonal i).filter fun x => x.1 ≤ A).card ≤
      (Finset.range (A + 1)).card :=
    Finset.card_le_card_of_injOn Prod.fst (fun x hx => by simp_all) fun x hx y hy h => by
      simp at hx hy
      exact Prod.ext h (by omega)
  exact_mod_cast this.trans (Finset.card_range _).le

theorem w699150.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : w699150 P B) (hB : B ≤ B') :
    w699150 P B' :=
  fun e => (h e).trans hB

theorem w699150.add {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : w699150 P B) (hQ :
    w699150 Q C) :
    w699150 (P + Q) (B + C) := fun e => by
  rw [w296055]
  exact (w643845 _ _).trans (add_le_add (hP e) (hQ e))

theorem w699150.v480196 {P : (𝓞 F)[X][X]} {B : ℝ} (hP : w699150 P B) : w699150
    (-P) B := fun e => by
  rw [w471993, w351187]
  exact hP e

theorem w699150.v121055 {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : w699150 P B) (hQ :
    w699150 Q C) :
    w699150 (P - Q) (B + C) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.v480196

theorem w699150.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ} (w046396 : w290033 A T P) (hP :
    w699150 P B)
    (hQ : w699150 Q C) : w699150 (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hBC := mul_nonneg hP.v479103 hQ.v479103
  simp only [w112503, coeff_mul, finsetSum_coeff]
  rw [mul_assoc]
  refine w294713 (mul_nonneg (by positivity) hBC) _
    (fun x _ hx => by simp [coeff_eq_zero_of_natDegree_lt (w046396.1.trans_lt hx)]) fun x _ => ?_
  refine w294713 hBC _
    (fun y _ hy => by simp [coeff_eq_zero_of_natDegree_lt ((w046396.2 x.1).trans_lt hy)]) fun y _ => ?_
  exact (w882271 _ _).trans
    (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (w315641 _) hP.v479103)

theorem w699150.v367928 {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (w046396 : w290033 A T P) (hP
    : w699150 P B) :
    w699150 (Polynomial.derivative P) (A * B) := by
  rintro ⟨i, j⟩
  simp only [w112503, coeff_derivative]
  rcases le_or_gt (i + 1) A with hi | hi
  · rw [← Nat.cast_succ, coeff_mul_natCast]
    exact (w035782 _ (hP (i + 1, j))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hP.v479103)
  · simp [coeff_eq_zero_of_natDegree_lt (w046396.1.trans_lt hi), w016771,
      mul_nonneg (Nat.cast_nonneg A) hP.v479103]

theorem w699150.w059040 {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (w046396 : w290033 A T P)
    (hP : w699150 P B) :
    w699150 (w059040 P) (T * B) := by
  rintro ⟨i, j⟩
  simp only [w112503, w290188, coeff_derivative]
  rcases le_or_gt (j + 1) T with hj | hj
  · rw [← Nat.cast_succ]
    exact (w035782 _ (hP (i, j + 1))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hP.v479103)
  · simp [coeff_eq_zero_of_natDegree_lt ((w046396.2 i).trans_lt hj), w016771,
      mul_nonneg (Nat.cast_nonneg T) hP.v479103]

private theorem w097814 (e : ℕ × ℕ) :
    w699150 (w460232 e : (𝓞 F)[X][X]) 1 := fun f => by
  rw [w313185]
  split_ifs <;> simp [w171628, w016771]

private theorem w605672 {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    {Λ : ℝ} (hG : w603371 a N G)
    (hΛ : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) :
    w699150 (w899477 G) (Real.exp Λ) := by
  classical
  rintro ⟨i, j⟩
  rw [w901105, ← Finset.sum_filter]
  have hcard : ((G.coeff i).support.filter fun m => j = m 1).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm m' hm' => ?_
    rw [Finset.mem_filter] at hm hm'
    have h := (w631687 hG hm.1).2
    have h' := (w631687 hG hm'.1).2
    ext k
    fin_cases k <;> simp <;> omega
  refine (w605448 _ _ fun m _ => w267072 (hΛ i m)).trans ?_
  exact mul_le_of_le_one_left (Real.exp_pos _).le (by exact_mod_cast hcard)

end

private theorem w090781 {n m : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (E : ℝ) :
    4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m * E ^ 2 ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg E)
  calc 4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m
      ≤ 4 * ((n + 1) * (m + 1)) ^ 2 * (n + 1) ^ 2 * (m + 1) := by gcongr <;> linarith
    _ = 4 * ((n + 1) ^ 4 * (m + 1) ^ 3) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4) := by gcongr <;> norm_num
    _ = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 := by ring

private theorem w388429 {n m c E : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hc : c ≤ n + 1) (hE : 1 ≤ E) :
    (n + 1) * (m + 1) * (c * E) ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  calc (n + 1) * (m + 1) * (c * E) ≤ (n + 1) * (m + 1) * ((n + 1) * E) := by gcongr
    _ = 1 * ((n + 1) ^ 2 * (m + 1) ^ 1 * E ^ 1) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2) := by gcongr <;> norm_num
    _ = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by ring

section

def w392837 (a N : ℕ) : ℕ := 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4

end

theorem w455717 :
    ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ : ℝ),
      0 ≤ Λ →
      w603371 a N w452882 → (∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) :
          F))) ≤ Λ) →
      (∀ i j, Real.log (max 1 (house ((w799781 a N (w899477 w452882) i j : 𝓞 F) : F)))
          ≤
        2 * Λ + Real.log (w392837 a N)) ∧
      (∀ i j, Real.log (max 1 (house ((w022470 a N (w899477 w452882) i j :
          𝓞
        F) : F))) ≤ 2 * Λ + Real.log (w392837 a N)) := by
  intro a N F _ _ w452882 Λ hΛ hG w639332
  set E := Real.exp Λ
  set n : ℝ := (N : ℝ)
  set m : ℝ := ((a * N : ℕ) : ℝ)
  have hE : 1 ≤ E := Real.one_le_exp hΛ
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hK : (w392837 a N : ℝ) = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 := by
    simp [w392837, n, m]
  have w463900 : ∀ x : 𝓞 F, house (x : F) ≤ w392837 a N * E ^ 2 →
      Real.log (max 1 (house (x : F))) ≤ 2 * Λ + Real.log (w392837 a N) := fun x hx => by
    have hK1 : (1 : ℝ) ≤ w392837 a N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
      simp [w392837])
    refine w970215 (by positivity [Real.log_nonneg hK1]) ?_
    rwa [Real.exp_add, Real.exp_log (by positivity), mul_comm, show (2 : ℝ) * Λ = (2 : ℕ) * Λ by
      norm_num, Real.exp_nat_mul]
  have w046396 := w234267 hG
  have w736210 := w605672 hG w639332
  have hg := w736210.v367928 w046396
  have ht := w736210.w059040 w046396
  have w209727 := w046396.v367928
  have w891327 := w046396.w059040
  have hk : ∀ k, w290033 N (a * N) (w460232 (w484003 (N - 1) (a * N) k) : (𝓞 F)[X][X]) :=
    fun k => (w968655 _).mono ((w572210 k).1.trans (Nat.sub_le _ _))
      (w572210 k).2
  have hu := fun k => w097814 (F := F) (w484003 (N - 1) (a * N) k)
  have w745081 : ∀ {P : (𝓞 F)[X][X]} {c : ℝ}, c ≤ n + 1 →
      w699150 P ((n + 1) * (m + 1) * (c * E)) →
      w699150 P (w392837 a N * E ^ 2) := fun hc hP =>
    hP.mono (hK ▸ w388429 hn hm hc hE)
  refine ⟨fun o c => w463900 _ ?_, fun o c => w463900 _ ?_⟩
  · induction c using Fin.addCases with
    | left c =>
      simp only [w799781, Fin.addCases_left, w885033, w009119]
      have w525843 := (hg.mul w209727 ((hu c).w059040 (hk c))).v121055
        (ht.mul w891327 ((hu c).v367928 (hk c)))
      have w578125 := (hg.mul w209727 (hg.w059040 w209727)).v121055 (ht.mul w891327 (hg.v367928 w209727))
      refine ((hg.mul w209727 w525843).v121055 ((hu c).mul (hk c) w578125)).mono ?_ _
      rw [hK]
      exact (le_of_eq (by ring)).trans (w090781 hn hm E)
    | right c =>
      simp only [w799781, Fin.addCases_right]
      exact w745081 (c := 1) (by linarith)
        ((w736210.mul w046396 (w097814 _)).v480196.mono (le_of_eq (by ring))) _
  · induction c using Fin.addCases with
    | left c =>
      simp only [w022470, Fin.addCases_left]
      exact w745081 (c := 1) (by linarith) (((hu c).mul (hk c) w736210).mono (le_of_eq (by ring))) _
    | right c =>
      simp only [w022470, Fin.addCases_right]
      exact w745081 (c := n) (by linarith) (((hu c).mul (hk c) hg).mono (le_of_eq (by ring))) _

end w403962.w897473
