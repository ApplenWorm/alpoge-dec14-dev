module
public import P.M67886
import P.M95256

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 Finset

namespace w569964
variable {F : Type} [Field F]
lemma w319290 (w482950 : w648276) {G G' : ℕ → ℕ} (w922230 : Lift G G') (g k c : ℕ) (hc : c ≤ g) :
    let k' := 2 ^ c * (k + 1) - 1
    let D₀ := G (g + k')
    let D₁ := G (g + D₀)
    let g'' := D₁.factorial ^ 2 + (g + 1) * (D₁ + 1) + 2 * g +
      D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)
    let w900349 := G g''
    2 ^ w900349 * (4 * D₁).factorial ^ w900349 ≤ 2 ^ G' (g + k) ∧
      (3 * g + 3) * ((G g + 2 * g + 2) * (4 * D₁ + 2) + (D₁ ^ 2 + 1) ^ g) + g ^ 2 + 2 ≤ G' (g + k) ∧
      w627449^[4] (G g + 1) * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) ≤ G' (g + k) ∧
      G (g + D₁) + 2 * g + 1 ≤ G' (g + k) ∧
      D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) + g * (g + 1) + 2 ≤ G' (g + k) ∧
      G g ≤ G' g := by
  intro k' D₀ D₁ g'' w900349
  obtain ⟨hlt, -, -, hmono, w424931, w004267, -⟩ := w482950 G w922230.1
  set b := g + k
  have up : ∀ {x i j}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have add' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b := fun hx hy => (w424931 _ b _ _ hx hy).1
  have mul' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x * y ≤ G^[i + 1] b := fun hx hy => (w424931 _ b _ _ hx hy).2.1
  have pow' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x ^ y ≤ G^[i + 1] b :=
    fun hx hy => (w424931 _ b _ _ hx hy).2.2.1
  have w352388 : ∀ {x i}, x ≤ G^[i] b → 2 ^ x ≤ G^[i + 1] b := fun hx => (w424931 _ b _ _ hx hx).2.2.2.1
  have w345812 : ∀ {x i}, x ≤ G^[i] b → x.factorial ≤ G^[i + 1] b := fun hx => (w424931 _ b _ _ hx hx).2.2.2.2.1
  have app' : ∀ {x i}, x ≤ G^[i] b → G x ≤ G^[i + 1] b := fun hx => (w424931 _ b _ _ hx hx).2.2.2.2.2
  have hG' : ∀ i ≤ 99, ∀ x ≤ G^[i] b, x ≤ G' b := fun i hi x hx => (up hx hi).trans (w922230.2 b)
  have hg : g ≤ G^[0] b := by simp [b]
  have w740289 : ∀ n ≤ 10 ^ 9, n ≤ G^[3] b := fun n hn => hn.trans (w004267 b)
  have hg3 : g ≤ G^[3] b := up hg (by norm_num)
  have hc0 : c ≤ G^[0] b := hc.trans hg
  have w578897 : k + 1 ≤ G^[1] b := by simp only [Function.iterate_one]; have := hlt b; omega
  have hk' : k' ≤ G^[2] b := (Nat.sub_le _ _).trans (mul' (w352388 hc0) w578897)
  have w535767 : g + k' ≤ G^[3] b := add' (up hg (by norm_num)) hk'
  have w341762 : D₀ ≤ G^[4] b := app' w535767
  have w231841 : g + D₀ ≤ G^[5] b := add' (up hg (by norm_num)) w341762
  have w731726 : D₁ ≤ G^[6] b := app' w231841
  have w940935 : ∀ n ≤ 10 ^ 9, n ≤ G^[6] b := fun n hn => up (w740289 n hn) (by norm_num)
  have w444282 : g ≤ G^[6] b := up hg (by norm_num)
  have hL : 4 * D₁ ≤ G^[7] b := mul' (w940935 4 (by norm_num)) w731726
  have hL2 : 4 * D₁ + 2 ≤ G^[8] b := add' hL (up (w940935 2 (by norm_num)) (by norm_num))
  have w831488 : 4 * D₁ + 1 ≤ G^[8] b := add' hL (up (w940935 1 (by norm_num)) (by norm_num))
  have w620509 : (4 * D₁).factorial ≤ G^[8] b := w345812 hL
  have w848070 : D₁.factorial ≤ G^[7] b := w345812 w731726
  have w087058 : D₁.factorial ^ 2 ≤ G^[8] b := pow' w848070 (up (w940935 2 (by norm_num)) (by norm_num))
  have w388280 : G (g + D₁) ≤ G^[8] b := app' (add' w444282 w731726)
  have w020017 : D₁ ^ 2 ≤ G^[7] b := pow' w731726 (w940935 2 (by norm_num))
  have w591651 : D₁ ^ 2 + 1 ≤ G^[8] b := add' w020017 (up (w940935 1 (by norm_num)) (by norm_num))
  have w021809 : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ G^[11] b :=
    mul' (up w087058 (by norm_num)) (add' (up w388280 (by norm_num)) (mul' w591651 (up hg (by norm_num))))
  have hcard : (g + 1) * (D₁ + 1) ≤ G^[8] b :=
    mul' (add' w444282 (w940935 1 (by norm_num))) (add' w731726 (w940935 1 (by norm_num)))
  have h2g : 2 * g ≤ G^[4] b := mul' (w740289 2 (by norm_num)) hg3
  have w988809 : g'' ≤ G^[14] b :=
    add' (add' (add' (up w087058 (by norm_num)) (up hcard (by norm_num))) (up h2g (by norm_num))) (up w021809 (by norm_num))
  have w160814 : w900349 ≤ G^[15] b := app' w988809
  have hN : 2 ^ w900349 * (4 * D₁).factorial ^ w900349 ≤ G^[17] b := mul' (up (w352388 w160814) le_rfl) (pow' (up w620509 (by norm_num)) w160814)
  have w048693 : G g ≤ G^[1] b := app' hg
  refine ⟨?_, hG' 13 (by norm_num) _ ?_, hG' 21 (by norm_num) _ ?_, hG' 10 (by norm_num) _ ?_,
    hG' 13 (by norm_num) _ ?_, ?_⟩
  · calc _ ≤ G^[17] b := hN
      _ ≤ 2 ^ G^[17] b := (Nat.lt_two_pow_self).le
      _ ≤ 2 ^ G' b := Nat.pow_le_pow_right (by norm_num) (hG' 17 (by norm_num) _ le_rfl)
  · have h3g : 3 * g + 3 ≤ G^[5] b := add' (mul' (w740289 3 (by norm_num)) hg3) (up (w740289 3 (by norm_num)) (by norm_num))
    have hA : G g + 2 * g + 2 ≤ G^[6] b :=
      add' (add' (up w048693 (by norm_num)) h2g) (up (w740289 2 (by norm_num)) (by norm_num))
    have hB : (G g + 2 * g + 2) * (4 * D₁ + 2) ≤ G^[9] b := mul' (up hA (by norm_num)) hL2
    have hC : (D₁ ^ 2 + 1) ^ g ≤ G^[9] b := pow' w591651 (up hg (by norm_num))
    have w609937 : g ^ 2 ≤ G^[4] b := pow' hg3 (w740289 2 (by norm_num))
    exact add' (add' (mul' (up h3g (by norm_num)) (add' hB hC)) (up w609937 (by norm_num)))
      (up (w740289 2 (by norm_num)) (by norm_num))
  · have hrs : ∀ {x i}, 3 ≤ i → x ≤ G^[i] b → w627449 x ≤ G^[i + 3] b := by
      intro x i hi hx
      unfold w627449
      have h1 : x + 1 ≤ G^[i + 1] b := add' hx (up (w740289 1 (by norm_num)) hi)
      have h4 : 4 * (x + 1) ≤ G^[i + 2] b := mul' (up (w740289 4 (by norm_num)) (by omega)) h1
      exact pow' h4 (up (w740289 4 (by norm_num)) (by omega))
    have hx0 : G g + 1 ≤ G^[4] b := add' (up w048693 (by norm_num)) (w740289 1 (by norm_num))
    have r1 : w627449 (G g + 1) ≤ G^[7] b := hrs (by norm_num) hx0
    have r2 : w627449 (w627449 (G g + 1)) ≤ G^[10] b := hrs (by norm_num) r1
    have w080042 : w627449 (w627449 (w627449 (G g + 1))) ≤ G^[13] b := hrs (by norm_num) r2
    have w773159 : w627449 (w627449 (w627449 (w627449 (G g + 1)))) ≤ G^[16] b :=
      hrs (by norm_num) w080042
    have hR : w627449^[4] (G g + 1) ≤ G^[16] b := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
      exact w773159
    have hE : G g + 4 * D₁ + 2 ≤ G^[16] b := up
      (add' (add' (up w048693 (by norm_num)) (up hL (by norm_num))) (up (w740289 2 (by norm_num)) (by norm_num)) :
        G g + 4 * D₁ + 2 ≤ G^[9] b) (by norm_num)
    have w724209 : 4 * D₁ + 1 ≤ G^[16] b := up w831488 (by norm_num)
    have hP1 : w627449^[4] (G g + 1) * (4 * D₁ + 1) ≤ G^[17] b := mul' hR w724209
    exact up (mul' hP1 (up hE (by norm_num) : G g + 4 * D₁ + 2 ≤ G^[17] b)) (by norm_num)
  · exact add' (add' (up w388280 (by norm_num)) (up h2g (by norm_num))) (up (w740289 1 (by norm_num)) (by norm_num))
  · have w003901 : g * D₁ ^ 2 ≤ G^[8] b := mul' (up hg (by norm_num)) w020017
    have hC : (D₁ ^ 2 + 1) ^ g ≤ G^[9] b := pow' w591651 (up hg (by norm_num))
    have w660186 : 1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g ≤ G^[10] b :=
      add' (add' (up (w740289 1 (by norm_num)) (by norm_num)) w003901) hC
    have hgg : g * (g + 1) ≤ G^[5] b := mul' (up hg3 (by norm_num)) (add' hg3 (w740289 1 (by norm_num)))
    exact add' (add' (mul' (up w087058 (by norm_num)) w660186) (up hgg (by norm_num)))
      (up (w740289 2 (by norm_num)) (by norm_num))
  · have h1 : G g ≤ G^[99] g := by
      have := hmono 1 99 g g (by norm_num) le_rfl
      simpa using this
    exact h1.trans (w922230.2 g)

lemma w990838 {k K ι : Type} [Field k] [Field K] [Algebra k K] (w378007 : w963766) (𝓑 : v354052 k K)
    [DecidableEq ι] (P : v499093 𝓑.D ι) {i l : ι} (w425870 : i ≠ l) : P.x i 𝓑.t - P.x l 𝓑.t ≠ 0 := by
  have hli : LinearIndependent k ![(1 : K), 𝓑.t] := by
    rw [LinearIndependent.pair_iff]
    intro s c h
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul, add_zero, Algebra.smul_def, mul_one, map_eq_zero_iff _ (algebraMap k K).injective] at h
      exact ⟨h, rfl⟩
    · exfalso
      apply 𝓑.transcendental
      have ht : 𝓑.t = algebraMap k K (-s / c) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h
        rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero (algebraMap k K)).2 hc)]
        linear_combination h
      rw [ht]
      exact isAlgebraic_algebraMap _
  let e : Fin 2 ↪ ι := ⟨![i, l], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  have w557112 := w378007 k K 𝓑.D ι (Fin 2) P e ![1, 𝓑.t] hli
  rw [Matrix.det_fin_two] at w557112
  change P.x i 1 * P.x l 𝓑.t - P.x i 𝓑.t * P.x l 1 ≠ 0 at w557112
  rw [map_one, map_one, one_mul, mul_one] at w557112
  intro h
  apply w557112
  linear_combination -h

lemma w210307 {k K M : Type} [Field k] [Field K] [Algebra k K] (w378007 : w963766) (w875129 : w389901)
    [CharZero k] (𝓑 : v354052 k K) [DecidableEq M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M) :
    (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)).det ≠ 0 := by
  have h := w378007 k K 𝓑.D (𝓑.v185394 ⊕ M) 𝓑.v185394 P (j.trans ⟨Sum.inr, Sum.inr_injective⟩) 𝓑.s
    (w875129 k K 𝓑).1
  rw [← Matrix.det_transpose]
  exact h

lemma w481792 {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : v354052 F K}
    (w369169 : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (w488112 : v294081 w369169.L F) (D₀ D₁ g : ℕ) (hg : Fintype.card 𝓑.v185394 ≤ g) :
    (w877423 w369169 w488112 D₀ D₁).card ≤ (g + 1) * (D₁ + 1) := by
  classical
  unfold w877423
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
  exact Nat.mul_le_mul (by omega) (by omega)

omit [Field F] in
lemma w946831 {R A : Type} [CommSemiring R] [Fintype A] {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) : H.support.card ≤ (d + 1) ^ Fintype.card A := by
  classical
  have hle : ∀ β ∈ H.support, ∀ a, β a ≤ d := by
    intro β hβ a
    have w795580 : ∑ i ∈ β.support, β i = d := by
      have := hH (MvPolynomial.mem_support_iff.1 hβ)
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    by_cases ha : a ∈ β.support
    · rw [← w795580]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) ha
    · rw [Finsupp.notMem_support_iff.1 ha]; exact Nat.zero_le _
  let f : (A →₀ ℕ) → A → Fin (d + 1) := fun β a => ⟨min (β a) d, by omega⟩
  have hinj : Set.InjOn f H.support := by
    intro β hβ β' hβ' he
    ext a
    have := congr_arg (fun g => (g a : ℕ)) he
    simp only [f] at this
    rwa [min_eq_left (hle β hβ a), min_eq_left (hle β' hβ' a)] at this
  calc H.support.card ≤ (Finset.univ : Finset (A → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = (d + 1) ^ Fintype.card A := by simp

lemma w157086 (w695086 : w450958) {K L A τ : Type} [Field K] [Algebra F K] [Field L] [Algebra F L]
    [Fintype A] (x : K →ₐ[F] L) (s : A → K) (w810378 : MvPolynomial A F) {d : ℕ} (hH : w810378.IsHomogeneous d)
    (W : τ → L) (w529089 : A → τ) (w462661 : (A →₀ ℕ) → τ) (hs : ∀ a, W (w529089 a) = x (s a))
    (hc : ∀ β ∈ w810378.support, W (w462661 β) = x (algebraMap F K (w810378.coeff β))) (p : ℕ) :
    w913216 (p * (1 + Fintype.card A * d + (d + 1) ^ Fintype.card A)) W (x (MvPolynomial.aeval s w810378) ^ p) := by
  classical
  set g₀ := 1 + Fintype.card A * d + (d + 1) ^ Fintype.card A
  let term : (A →₀ ℕ) → MvPolynomial τ ℤ := fun β =>
    MvPolynomial.X (w462661 β) * ∏ a ∈ β.support, MvPolynomial.X (w529089 a) ^ β a
  let P0 : MvPolynomial τ ℤ := ∑ β ∈ w810378.support, term β
  have hmono : ∀ {g g' : ℕ} {Q : MvPolynomial τ ℤ}, g ≤ g' → v992012 g Q → v992012 g' Q :=
    fun hg hQ => (w695086 τ τ _ _ _ 0).1 hg hQ
  have hX : ∀ i, v992012 1 (MvPolynomial.X i : MvPolynomial τ ℤ) := (w695086 τ τ 0 0 0 0).2.2.1
  have w220495 : ∀ β ∈ w810378.support, v992012 (1 + Fintype.card A * d) (term β) := by
    intro β hβ
    have w675720 : ∀ a, β a ≤ d := by
      intro a
      have w795580 : ∑ i ∈ β.support, β i = d := by
        have := hH (MvPolynomial.mem_support_iff.1 hβ)
        simpa [Finsupp.weight_apply, Finsupp.sum] using this
      by_cases ha : a ∈ β.support
      · rw [← w795580]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) ha
      · rw [Finsupp.notMem_support_iff.1 ha]; exact Nat.zero_le _
    have w462571 : ∀ a ∈ β.support, v992012 d (MvPolynomial.X (w529089 a) ^ β a : MvPolynomial τ ℤ) := by
      intro a _
      have := (w695086 τ τ 1 0 (MvPolynomial.X (w529089 a)) 0).2.2.2.2.2.2.2.1 (hX _) (β a)
      exact hmono (by simpa using w675720 a) this
    have w728137 := ((w695086 τ A d 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 β.support
      (fun a => MvPolynomial.X (w529089 a) ^ β a) w462571).2
    have hcard : β.support.card * d ≤ Fintype.card A * d := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    exact (w695086 τ τ 1 (Fintype.card A * d) (MvPolynomial.X (w462661 β)) _).2.2.2.2.2.2.1 (hX _) (hmono hcard w728137)
  have hP0 : v992012 g₀ P0 := by
    have h := ((w695086 τ (A →₀ ℕ) (1 + Fintype.card A * d) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 w810378.support term
      w220495).1
    exact hmono (by have := w946831 hH; omega) h
  refine ⟨P0 ^ p, 1, (w695086 τ τ g₀ 0 P0 0).2.2.2.2.2.2.2.1 hP0 p, ?_, by simp, ?_⟩
  · have := (w695086 τ τ (p * g₀) 0 0 0).2.2.2.1 1 (by
      have : 1 ≤ 2 ^ (p * g₀) := Nat.one_le_two_pow
      simpa using this)
    simpa using this
  · rw [map_one, one_mul, map_pow]
    congr 1
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum]
    simp only [P0, term, map_sum, map_mul, map_prod, map_pow, MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [hc β hβ]
    simp only [hs]


lemma w331018 (hV : w189488) {K : Type} [NumberField F] [Field K] [Algebra F K] (O : v566686 F K)
    {A : Type} (v : A → K) (w573381 : ∀ a, v a ∈ O.1) (H : MvPolynomial A F) :
    MvPolynomial.aeval v H ∈ O.1 ∧
      v080867 O (MvPolynomial.aeval v H) = MvPolynomial.aeval (fun a => v080867 O (v a)) H := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  induction H using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact ⟨O.2.1 c, by simpa using hc c⟩
  | add p r hp hr =>
    have e := hφ (⟨_, hp.1⟩ + ⟨_, hr.1⟩)
    rw [map_add, hφ, hφ] at e
    refine ⟨by rw [map_add]; exact add_mem hp.1 hr.1, ?_⟩
    rw [map_add, map_add, ← hp.2, ← hr.2, e]; rfl
  | mul_X p a hp =>
    have e := hφ (⟨_, hp.1⟩ * ⟨_, w573381 a⟩)
    rw [map_mul, hφ, hφ] at e
    refine ⟨by rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp.1 (w573381 a), ?_⟩
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ← hp.2, e]; rfl

lemma v855644 {L : Type} [Field L] (z : v294081 L F) {a : L} (ha : a ∈ z.A) (n : ℕ) :
    z.val (a ^ n) = z.val a ^ n := by
  have han : a ^ n ∈ z.A := z.A.pow_mem ha n
  simp only [v294081.val, ha, han, ↓reduceDIte]
  rw [← map_pow]; rfl

lemma w123082 {R A : Type} [CommRing R] (v : A → R) {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    w578634 (fun _ : Unit => v) H = MvPolynomial.C (MvPolynomial.aeval v H) * MvPolynomial.X () ^ d := by
  unfold w578634
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  conv_lhs => rw [MvPolynomial.as_sum H]
  conv_rhs => rw [MvPolynomial.as_sum H]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hd : ∑ i ∈ β.support, β i = d := by
    have := hH (MvPolynomial.mem_support_iff.1 hβ)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd, MvPolynomial.algebraMap_eq,
    ← map_pow, ← map_prod]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, map_mul]
  ring

lemma w779220 {R A : Type} [CommRing R] (v : A → R) {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    (w578634 (fun _ : Unit => v) H).coeff (Finsupp.single () d) = MvPolynomial.aeval v H := by
  rw [w123082 v hH, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
  simp


lemma w323046 (hV : w189488) {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : v354052 F K}
    {q : 𝓑.v185394 → v566686 F K} {M : Type} [DecidableEq M] {P : v499093 𝓑.D (𝓑.v185394 ⊕ M)} {z : v294081 P.L F}
    {x : M → v566686 F K} (hz : w112320 P z (Sum.elim q x)) (i : M) (hs : ∀ a, 𝓑.s a ∈ (x i).1)
    (w810378 : MvPolynomial 𝓑.v185394 F) (p : ℕ) :
    z.val (P.x (.inr i) (MvPolynomial.aeval 𝓑.s w810378) ^ p) =
      MvPolynomial.aeval (fun a => z.val (v821038 P (.inr i) a)) w810378 ^ p := by
  obtain ⟨hmem, w107972⟩ := w331018 hV (x i) 𝓑.s hs w810378
  have h1 := hz.mem (.inr i) _ hmem
  have w573381 : ∀ a, z.val (v821038 P (.inr i) a) = v080867 (x i) (𝓑.s a) := fun a => (hz.mem (.inr i) _ (hs a)).2
  rw [v855644 z h1.1, h1.2]
  simp only [Sum.elim_inr] at w107972 ⊢
  rw [w107972]
  simp_rw [w573381]

lemma w092916 (hV : w189488) {K : Type} [NumberField F] [Field K] [Algebra F K]
    {𝓑 : v354052 F K} {q : 𝓑.v185394 → v566686 F K} {M : Type} [DecidableEq M] {P : v499093 𝓑.D (𝓑.v185394 ⊕ M)}
    {z : v294081 P.L F} {x : M → v566686 F K} (hz : w112320 P z (Sum.elim q x)) (i : M)
    (hs : ∀ a, 𝓑.s a ∈ (x i).1) (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w)
    {w810378 : MvPolynomial 𝓑.v185394 F} {d : ℕ} (hH : w810378.IsHomogeneous d) (hc : ∀ β, w (w810378.coeff β) ≤ 1)
    {μ : ℝ} (hμ : 0 ≤ μ) (w573381 : ∀ a, w (z.val (v821038 P (.inr i) a)) ≤ μ) (p : ℕ) :
    w (z.val (P.x (.inr i) (MvPolynomial.aeval 𝓑.s w810378) ^ p)) ≤ μ ^ (d * p) := by
  rw [w323046 hV hz i hs w810378 p, map_pow, pow_mul]
  exact pow_le_pow_left₀ (w.nonneg _) (w764734 w hna hH hc hμ w573381) p

lemma w746978 [CharZero F] {L : ℕ} {A : Type} (w : AbsoluteValue F ℝ) (S : v100803 F Unit L)
    (μ ν θ : ℝ) (hS : ∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ ^ α i) * ν ^ ρ)
    {w810378 : MvPolynomial A F} {d p : ℕ} (hH : w810378.IsHomogeneous d) (v : A → F) {ρ : ℝ} {l : ℕ}
    (w773502 : ∀ β : Unit →₀ ℕ, (w578634 (fun _ : Unit => v) (w810378 ^ p)).coeff β ∈
      S.V (β.sum fun i k => k • Pi.single i 1) ρ l) :
    w (MvPolynomial.aeval v w810378 ^ p) ≤ θ ^ l * μ ^ (d * p) * ν ^ ρ := by
  have hHp : (w810378 ^ p).IsHomogeneous (d * p) := by
    simpa [mul_comm] using hH.pow p
  have h := (hS _ _ _ _).1 (w773502 (Finsupp.single () (d * p)))
  rw [w779220 v hHp, map_pow] at h
  have hw : ((Finsupp.single () (d * p)).sum fun i k => k • (Pi.single i 1 : Unit → ℤ)) =
      fun _ => ((d * p : ℕ) : ℤ) := by
    rw [Finsupp.sum_single_index (by simp)]; ext u; simp
  rw [hw] at h
  simpa only [Finset.univ_unique, Finset.prod_singleton, zpow_natCast] using h

lemma w051990 [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

lemma w472959 [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

lemma w039562 {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (p : F[X]) (hp : p.natDegree ≤ g) (hph : ∀ j, ht (p.coeff j) ≤ H) :
    v208099 F t y g H (Polynomial.aeval t p) := by
  refine ⟨Polynomial.C p, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, ?_⟩
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hp
    · simp
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hph j
    · simpa [w472959] using hH
  · rw [Polynomial.coeff_one]; split_ifs
    · simpa [ht, Height.logHeight₁_one] using hH
    · simpa [w472959] using hH
  · simp

lemma w471496 {K : Type} [NumberField F] [Field K] [Algebra F K] {t y f : K} {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hf : v208099 F t y g H f) (j : ℕ) : v208099 F t y (g + j) H (t ^ j * f) := by
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, he⟩ := hf
  refine ⟨A * Polynomial.C (Polynomial.X ^ j), B, hB, ⟨?_, fun i => ?_⟩, w259668.trans (Nat.le_add_right _ _),
    fun i n => ?_, w081617, ?_⟩
  · exact (Polynomial.natDegree_mul_C_le _ _).trans (hA.1.trans (Nat.le_add_right _ _))
  · rw [Polynomial.coeff_mul_C]
    exact (Polynomial.natDegree_mul_le).trans (add_le_add (hA.2 i) (by simp))
  · rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact w318764 i _
    · simpa [w472959] using hH
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← he]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Polynomial.aeval_X]
    ring

lemma w675555 {τ L : Type} [CommRing L] [Nontrivial L] {g : ℕ} (w : τ → L)
    (Q : MvPolynomial τ ℤ) (hQ : v992012 g Q) : w913216 g w (MvPolynomial.aeval w Q) := by
  refine ⟨Q, 1, hQ, ⟨by simp, ?_⟩, by simp, by simp⟩
  have h1 : (1 : MvPolynomial τ ℤ).support = {0} := by simp
  simp [h1, Nat.one_le_two_pow]

lemma w722807 {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (z : v294081 L F) (w892880 : Matrix ι ι L)
    (h : ∀ b c, w892880 b c ∈ z.A) : w892880.det ∈ z.A ∧ z.val w892880.det = (w892880.map z.val).det := by
  set w922881 : Matrix ι ι z.A := fun b c => ⟨w892880 b c, h b c⟩ with w229801
  have h1 : w892880 = w922881.map z.A.subtype := by ext b c; rfl
  have h2 : w892880.map z.val = w922881.map z.φ := by
    ext b c
    simp only [Matrix.map_apply, v294081.val, h b c, ↓reduceDIte, w229801]
    rfl
  have w557112 : w892880.det = z.A.subtype w922881.det := by
    rw [RingHom.map_det]; exact congrArg Matrix.det h1
  refine ⟨by rw [w557112]; exact (w922881.det).2, ?_⟩
  rw [h2, ← (show z.φ w922881.det = (w922881.map z.φ).det from RingHom.map_det z.φ w922881), w557112]
  have hm : z.A.subtype w922881.det ∈ z.A := (w922881.det).2
  simp only [v294081.val, hm, ↓reduceDIte]
  rfl

lemma v701206 {L : Type} [Field L] (z : v294081 L F) {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  have hab : a - b ∈ z.A := z.A.sub_mem ha hb
  simp only [v294081.val, ha, hb, hab, ↓reduceDIte]
  rw [← map_sub]; rfl

lemma w112910 [NumberField F] (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w731930 : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [w731930] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

lemma w455583 [NumberField F] (c : ℕ) : ht (c : F) ≤ c := by
  induction c with
  | zero => simp [ht, Height.logHeight₁_zero]
  | succ c ih =>
    have h1 : ht (1 : F) = 0 := by simp [ht, Height.logHeight₁_one]
    have h := w112910 (c : F) 1
    have hl : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    push_cast
    linarith

lemma w645985 [NumberField F] (x : F) : ht (-x) = ht x := by
  simp [ht, Height.logHeight₁_neg]

lemma w856653 {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {Hc : ℝ} (c : F)
    (hc : ht c ≤ Hc) : v208099 F t y 1 Hc (t - algebraMap F K c) := by
  have w069535 : 0 ≤ Hc := (w051990 c).trans hc
  have he : t - algebraMap F K c = Polynomial.aeval t (Polynomial.X - Polynomial.C c) := by simp
  rw [he]
  refine w039562 t y w069535 _ (Polynomial.natDegree_X_sub_C_le c) fun j => ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs with h1 h2
  · omega
  · simpa [ht, Height.logHeight₁_one] using w069535
  · simpa [w645985] using hc
  · simpa [w472959] using w069535

lemma w704601 {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {Hc : ℝ} (c : F)
    (hc : ht c ≤ Hc) : v208099 F t y 0 Hc (algebraMap F K c) := by
  have w069535 : 0 ≤ Hc := (w051990 c).trans hc
  have he : algebraMap F K c = Polynomial.aeval t (Polynomial.C c) := by simp
  rw [he]
  refine w039562 t y w069535 _ (by simp) fun j => ?_
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hc
  · simpa [w472959] using w069535

lemma w310574 {a H c : ℝ} (ha : a ≤ H) (hH : 0 ≤ H) (hc : 1 ≤ c) : a ≤ c * (1 + H) := by
  nlinarith

lemma w924539 {a H c : ℝ} (ha : a ≤ c) (h0 : 0 ≤ a) (hH : 0 ≤ H) : a ≤ c * (1 + H) := by
  nlinarith

lemma w786339 {R m D₁ Gg G'' : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm' : m + 1 ≤ 4 * D₁ + 1)
    (w347809 : R * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2) ≤ G'') :
    (R : ℝ) * ((m : ℝ) + 1) * (1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1)) ≤ G'' * (1 + H) := by
  have w463900 : Real.log ((m : ℝ) + 1) ≤ m := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m + 1); linarith
  have w944736 : ((m : ℝ) + 1) ≤ 4 * D₁ + 1 := by exact_mod_cast hm'
  have w392928 : (R : ℝ) * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2) ≤ G'' := by exact_mod_cast w347809
  have w221876 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have w736210 : (0 : ℝ) ≤ Gg := Nat.cast_nonneg _
  have hinner : 1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1) ≤ (Gg + 4 * D₁ + 2) * (1 + H) := by
    have : (m : ℝ) ≤ 4 * D₁ := by linarith
    nlinarith
  calc (R : ℝ) * ((m : ℝ) + 1) * (1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1))
      ≤ ((R : ℝ) * (4 * D₁ + 1)) * ((Gg + 4 * D₁ + 2) * (1 + H)) := by
        push_cast
        apply mul_le_mul (mul_le_mul_of_nonneg_left w944736 w221876) hinner
        · have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ m + 1); positivity
        · positivity
    _ = ((R : ℝ) * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2)) * (1 + H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right w392928 (by linarith)

lemma w811623 {τ L : Type} [CommRing L] {g g' : ℕ} {W : τ → L} {u : L} (hu : w913216 g W u)
    (hg : g ≤ g') : w913216 g' W u := by
  obtain ⟨a, b, ha, hb, w055743, he⟩ := hu
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans (Nat.pow_le_pow_right two_pos hg)⟩,
    ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, w055743, he⟩

lemma w979007 {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : v354052 F K}
    {q : 𝓑.v185394 → v566686 F K} {M : Type} [DecidableEq M] {P : v499093 𝓑.D (𝓑.v185394 ⊕ M)} {z : v294081 P.L F}
    {x : M → v566686 F K} (hz : w112320 P z (Sum.elim q x)) (i : M) {f : K} (hf : f ∈ (x i).1)
    (hDf : 𝓑.D f ∈ (x i).1) (w713276 : v080867 (x i) f ≠ 0) :
    z.val (P.pd (.inr i) (P.x (.inr i) f) / P.x (.inr i) f) = v080867 (x i) (𝓑.D f) / v080867 (x i) f := by
  have h1 := hz.mem (.inr i) f hf
  have h2 := hz.mem (.inr i) _ hDf
  simp only [Sum.elim_inr] at h1 h2
  simp only [P.w981607, ↓reduceIte]
  have hinv := hz.inv _ h1.1 (by rw [h1.2]; exact w713276)
  have hmul : z.val (P.x (.inr i) (𝓑.D f) * (P.x (.inr i) f)⁻¹) =
      z.val (P.x (.inr i) (𝓑.D f)) * z.val (P.x (.inr i) f)⁻¹ := by
    have hab := z.A.mul_mem h2.1 hinv
    simp only [v294081.val, h2.1, hinv, hab, ↓reduceDIte]
    rw [← map_mul]; rfl
  have w313712 : z.val (P.x (.inr i) f) * z.val (P.x (.inr i) f)⁻¹ = 1 := by
    have hab := z.A.mul_mem h1.1 hinv
    have hx0 : P.x (.inr i) f ≠ 0 := by
      intro h0; apply w713276; rw [← h1.2, h0]; simp only [v294081.val, z.A.zero_mem, ↓reduceDIte]; exact map_zero z.φ
    have : z.val (P.x (.inr i) f * (P.x (.inr i) f)⁻¹) = 1 := by
      rw [mul_inv_cancel₀ hx0]; simp only [v294081.val, z.A.one_mem, ↓reduceDIte]; exact map_one z.φ
    rw [← this]
    simp only [v294081.val, h1.1, hinv, hab, ↓reduceDIte]
    rw [← map_mul]; rfl
  rw [div_eq_mul_inv, hmul, h2.2, div_eq_mul_inv, eq_inv_of_mul_eq_one_right w313712, h1.2]

lemma w438349 {K : Type} [Field K] [Algebra F K] {D : Derivation F K K} {ι : Type} [DecidableEq ι]
    (P : v499093 D ι) (i : ι) (f : K) : P.x i f ∈ P.v121055 {i} :=
  IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨i, rfl, f, rfl⟩)

end w569964
end w387988.w897473
