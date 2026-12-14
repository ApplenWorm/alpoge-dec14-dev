import Mathlib
import P.M34023
import P.M16059

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821

namespace w329561

open w160848 w099071 w211692 MvPolynomial

noncomputable section

attribute [local instance] Classical.propDecidable

theorem w844245 {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) (F : MvPolynomial (Fin n) ℂ)
    (h : ∀ y ∈ w099071.w687955 q, aeval y F = 0) : F ∈ q := by
  have : F ∈ vanishingIdeal ℂ (zeroLocus ℂ q) := h
  rwa [vanishingIdeal_zeroLocus_eq_radical, hq.radical] at this

theorem w731168 {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) : ∃ y, y ∈ w099071.w687955 q := by
  by_contra h
  push Not at h
  exact hq.ne_top ((Ideal.eq_top_iff_one q).2 (w844245 hq 1 fun y hy => absurd hy (h y)))

def w284578 (phi : w364640) (N : ℕ) : MvPolynomial (Fin 2) ℚ := if h : 1 ≤ N then (phi N h).choose else 0

theorem w415977 (phi : w364640) {N : ℕ} (h : 1 ≤ N) : (w284578 phi N).totalDegree ≤ 2 * N ^ 4 ∧
    ∀ x y : ℂ, aeval ![x, y] (w284578 phi N) = 0 ↔ w528275 N x y := by
  unfold w284578; rw [dif_pos h]; exact (phi N h).choose_spec

theorem w805590 (phi : w364640) (N : ℕ) : (w284578 phi N).totalDegree ≤ 2 * N ^ 4 := by
  by_cases h : 1 ≤ N
  · exact (w415977 phi h).1
  · unfold w284578; rw [dif_neg h]; simp

def w539019 {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin n) ℂ :=
  map (algebraMap ℚ ℂ) (rename ![i, k] P)

theorem w610260 {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) (y : Fin n → ℂ) :
    aeval y (w539019 i k P) = aeval ![y i, y k] P := by
  unfold w539019
  rw [aeval_map_algebraMap, aeval_rename]
  have : y ∘ ![i, k] = ![y i, y k] := by
    funext j
    fin_cases j <;> rfl
  rw [this]

theorem w981526 {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) :
    (w539019 i k P).totalDegree ≤ P.totalDegree := by
  unfold w539019
  refine le_trans (b := (rename ![i, k] P).totalDegree) ?_ (totalDegree_rename_le _ _)
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem w407056 {n : ℕ} (K : IntermediateField ℚ ℂ) (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) (m : Fin n →₀ ℕ) :
    (w539019 i k P).coeff m ∈ (K : Set ℂ) := by
  unfold w539019
  rw [coeff_map]
  exact K.algebraMap_mem _

def gen {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ)) : MvPolynomial (Fin n) ℂ :=
  if h : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q' then h.choose
  else 0

theorem w602428 {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ))
    (h : gen K δ p q' ∉ q') : gen K δ p q' ∈ p ∧ (gen K δ p q').totalDegree ≤ δ ∧ ∀ m, (gen K δ p q').coeff m ∈ K := by
  unfold gen at h ⊢
  by_cases hx : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q'
  · rw [dif_pos hx]; exact hx.choose_spec.1
  · rw [dif_neg hx] at h; exact absurd q'.zero_mem h

theorem w839729 {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ))
    (hx : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q') :
    gen K δ p q' ∈ p ∧ gen K δ p q' ∉ q' := by
  unfold gen; rw [dif_pos hx]; exact ⟨hx.choose_spec.1.1, hx.choose_spec.2⟩

def w978905 (ν : ℕ → ℕ) (A D n e : ℕ) : ℕ := 4 * A * D * ν (e ^ ex n ^ (n + 1))
def w298886 (ν : ℕ → ℕ) (A B D n e : ℕ) : ℕ := w978905 ν A D n e ^ (32 * w927159 B)

theorem w714227 (n : ℕ) : ex n ^ (n + 1) ≠ 0 := by
  apply pow_ne_zero
  have : n + 8 ≤ ex n := by unfold ex; exact w765902 3 (n + 8)
  omega

theorem w589584 {ν : ℕ → ℕ} (hν : Monotone ν) (A D n : ℕ) : Monotone (w978905 ν A D n) := fun a b hab => by
  unfold w978905; exact Nat.mul_le_mul_left _ (hν (Nat.pow_le_pow_left hab _))

theorem w600322 {ν : ℕ → ℕ} (hν : ∀ x, x ≤ ν x) {A D : ℕ} (hA : 1 ≤ A) (hD : 1 ≤ D) (n e : ℕ) :
    e ≤ w978905 ν A D n e := by
  unfold w978905
  have h1 : e ≤ e ^ ex n ^ (n + 1) := Nat.le_self_pow (w714227 n) e
  have h2 : 1 ≤ 4 * A * D := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 4 by norm_num) hA) hD
    simpa using this
  calc e ≤ ν (e ^ ex n ^ (n + 1)) := h1.trans (hν _)
    _ = 1 * ν (e ^ ex n ^ (n + 1)) := (one_mul _).symm
    _ ≤ 4 * A * D * ν (e ^ ex n ^ (n + 1)) := Nat.mul_le_mul_right _ h2

theorem v032406 (n : ℕ) : (n + 1) ^ 2 ≤ 2 ^ (n + 10) := by
  have key : ∀ n : ℕ, (n + 5) ^ 2 ≤ 2 ^ (n + 5) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, pow_succ 2 (n + 5)]
      have h1 : (n + 5 + 1) ^ 2 ≤ 2 * (n + 5) ^ 2 := by ring_nf; nlinarith [sq_nonneg n]
      omega
  calc (n + 1) ^ 2 ≤ (n + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ 2 ^ (n + 5) := key n
    _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem w577857 {g : ℕ → ℕ} (hg : ∀ x, x ≤ g x) (δ : ℕ) : ∀ j, δ ≤ g^[j] δ
  | 0 => le_rfl
  | j + 1 => by rw [Function.iterate_succ_apply']; exact (w577857 hg δ j).trans (hg _)

theorem w744359 {n : ℕ} {K : Set ℂ} {e e' : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (h : w239815 K e q)
    (he : e ≤ e') : w239815 K e' q := by
  unfold w239815 at h ⊢
  intro S hS
  obtain ⟨G, hG, h0, hd, w573381, hc⟩ := h S hS
  exact ⟨G, hG, h0, hd.trans he, w573381, hc⟩

theorem w193635 {X Y : ℝ} {x : ℂ} (h : w843272 X x) (hXY : X ≤ Y) : w843272 Y x := by
  unfold w843272 at h ⊢
  obtain ⟨τ, a, b, c, e1, e2, w694113, w033666⟩ := h
  exact ⟨τ, a, b, c, e1, e2, w694113, w033666.trans hXY⟩

end

end w329561

open w160848 w099071 w211692 MvPolynomial w329561

attribute [local instance] Classical.propDecidable in
theorem w887455 : w660110 → w254642 → w364640 → w210499 → w577461 := by
  intro tree w802905 phi w885355 A B ν n δ D K p hyp hFG w051294 w644954 w469651
  have hA : 1 ≤ A := hyp.one
  have hD : 1 ≤ D := by
    obtain ⟨r, t, K₀, -, hfd, hfr, -⟩ := hFG
    have := Module.finrank_pos (R := w099071.C.w297251 t) (M := K₀)
    omega
  have hk : 1 ≤ w927159 B := Nat.succ_le_of_lt (by unfold w927159; positivity)
  have w525143 : ∀ e, e ≤ w978905 ν A D n e := w600322 hyp.le hA hD n
  have w108657 : Monotone (w978905 ν A D n) := w589584 hyp.mono A D n
  have hfm : Monotone (w298886 ν A B D n) := fun a b hab => Nat.pow_le_pow_left (w108657 hab) _
  have hfl : ∀ x, x ≤ w298886 ν A B D n x := fun x =>
    (w525143 x).trans (Nat.le_self_pow (by omega) _)
  have hg : (fun e => w298886 ν A B D n e ^ 2 ^ (n + 5)) = w319538 ν A B D n := by
    funext e
    show (w978905 ν A D n e ^ (32 * w927159 B)) ^ 2 ^ (n + 5) = w978905 ν A D n e ^ (w927159 B * 2 ^ (n + 10))
    have hex : 32 * w927159 B * 2 ^ (n + 5) = w927159 B * 2 ^ (n + 10) := by
      rw [pow_add 2 n 10, pow_add 2 n 5]; ring
    rw [← pow_mul, hex]
  have w435384 : ∀ x, x ≤ w319538 ν A B D n x := fun x => by
    show x ≤ w978905 ν A D n x ^ (w927159 B * 2 ^ (n + 10))
    exact (w525143 x).trans (Nat.le_self_pow (Nat.mul_pos (by omega) (by positivity)).ne' _)
  have hsep : ∀ e q', δ ≤ e → q'.IsPrime → w239815 (K : Set ℂ) e q' →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ w298886 ν A B D n e ∧
        (∀ F ∈ Fs, w662836 (K : Set ℂ) (w298886 ν A B D n e) Finset.univ F ∧ F ∉ q') ∧
          ∀ q ∈ {q | w348806 w316019 p q}, q' < q → ∃ F ∈ Fs, F ∈ q := by
    intro e q' he hq' w795580
    have w553982 : 2 ≤ w978905 ν A D n e := (w644954.trans he).trans (w525143 e)
    have hW : w978905 ν A D n e ≤ w978905 ν A D n e ^ (2 * w927159 B) := Nat.le_self_pow (by omega) _
    set V := w978905 ν A D n e with w885043
    set W := V ^ (2 * w927159 B) with w591657
    have hX : w698149 ν A B D n e = W := rfl
    have hfe : w298886 ν A B D n e = V ^ (32 * w927159 B) := rfl
    have w097741 : W ^ 16 ≤ w298886 ν A B D n e := by
      rw [hfe, w591657, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have w499687 : 2 ≤ W := w553982.trans hW
    let T : Finset (MvPolynomial (Fin n) ℂ) :=
      (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (W + 1)).image
        (fun x : Fin n × Fin n × ℕ => w539019 x.1 x.2.1 (w284578 phi x.2.2))
    refine ⟨(insert (gen (K : Set ℂ) δ p q') T).filter (· ∉ q'), ?_, ?_, ?_⟩
    ·
      have hn : n ≤ W := w051294.trans (he.trans ((w525143 e).trans hW))
      calc ((insert (gen (K : Set ℂ) δ p q') T).filter (· ∉ q')).card
          ≤ (insert (gen (K : Set ℂ) δ p q') T).card := Finset.card_filter_le _ _
        _ ≤ T.card + 1 := Finset.card_insert_le _ _
        _ ≤ n * (n * (W + 1)) + 1 := by
          have h : T.card ≤ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (W + 1)).card := Finset.card_image_le
          simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range] at h
          omega
        _ ≤ W * (W * (W + 1)) + 1 := by gcongr
        _ ≤ W ^ 16 := by
          have h3 : W * (W * (W + 1)) + 1 ≤ W ^ 4 := by
            have a1 : 2 * W ^ 3 ≤ W * W ^ 3 := Nat.mul_le_mul_right _ w499687
            have a2 : 2 * W ^ 2 ≤ W * W ^ 2 := Nat.mul_le_mul_right _ w499687
            have a3 : 2 * W ≤ W * W := Nat.mul_le_mul_right _ w499687
            have e1 : W * W ^ 3 = W ^ 4 := by ring
            have e2 : W * W ^ 2 = W ^ 3 := by ring
            have w694113 : W * (W * (W + 1)) = W ^ 3 + W * W := by ring
            have w033666 : W * W = W ^ 2 := by ring
            rw [w694113]; rw [e1] at a1; rw [e2] at a2; rw [w033666] at a3 ⊢
            omega
          exact h3.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
        _ ≤ w298886 ν A B D n e := w097741
    · intro F hF
      rw [Finset.mem_filter] at hF
      obtain ⟨hF, hnq⟩ := hF
      have w713276 : F ≠ 0 := fun h0 => hnq (h0 ▸ q'.zero_mem)
      rcases Finset.mem_insert.1 hF with rfl | hT
      · obtain ⟨-, hd, hc⟩ := w602428 (K : Set ℂ) δ p q' hnq
        refine ⟨⟨w713276, hd.trans (he.trans (hfl e)), Finset.subset_univ _, hc⟩, hnq⟩
      · obtain ⟨⟨i, k', N⟩, hmem, rfl⟩ := Finset.mem_image.1 hT
        have hN : N ≤ W := by
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hmem
          omega
        refine ⟨⟨w713276, ?_, Finset.subset_univ _, w407056 K i k' _⟩, hnq⟩
        calc (w539019 i k' (w284578 phi N)).totalDegree ≤ 2 * N ^ 4 := (w981526 _ _ _).trans (w805590 phi N)
          _ ≤ 2 * W ^ 4 := by gcongr
          _ ≤ W ^ 16 := by
            have h5 : 2 * W ^ 4 ≤ W ^ 5 := by
              rw [pow_succ, mul_comm 2]; exact Nat.mul_le_mul_left _ w499687
            exact h5.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
          _ ≤ w298886 ν A B D n e := w097741
    · intro q hq hlt
      have w884245 : w348806 w316019 p q := hq
      unfold w348806 at w884245
      obtain ⟨hqp, hpq, w808703⟩ := w884245
      by_cases hpq' : p ≤ q'
      · have hd := w808703 q' hq' hpq' hlt
        obtain ⟨i, k', N, hN, w264725, hnot⟩ :=
          w802905 A B ν n e D K q' q hyp hFG (w644954.trans he) hq' hqp hlt.le w795580 hd
        have hN1 : 1 ≤ N := by
          by_contra h0
          obtain ⟨y, hy⟩ := w731168 hqp
          obtain ⟨τ, τ', h1, -, -⟩ := w264725 y hy
          have h2 : (0 : ℝ) < (τ' : ℂ).im := τ'.2
          rw [h1, show N = 0 by omega] at h2
          simp at h2
        have hspec := (w415977 phi hN1).2
        refine ⟨w539019 i k' (w284578 phi N), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(i, k', N), ?_, rfl⟩), ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
            rw [← hX]; omega
          · intro hmem
            apply hnot
            intro y hy
            rw [← hspec, ← w610260]
            exact hy _ hmem
        · exact w844245 hqp _ fun y hy => by rw [w610260, hspec]; exact w264725 y hy
      · have hx : ∃ F : MvPolynomial (Fin n) ℂ,
            (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ (K : Set ℂ)) ∧ F ∉ q' := by
          by_contra w713276
          push Not at w713276
          apply hpq'
          unfold w350593 at w469651
          rw [w469651]
          exact (Ideal.radical_mono (Ideal.span_le.2 fun F hF => w713276 F hF)).trans hq'.radical.le
        obtain ⟨hg1, hg2⟩ := w839729 (K : Set ℂ) δ p q' hx
        exact ⟨gen (K : Set ℂ) δ p q', Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hg2⟩, hpq hg1⟩
  obtain ⟨hfin, hcard, w795580⟩ := tree n δ K (w298886 ν A B D n) {q | w348806 w316019 p q} w051294 w644954 hfm hfl
    (fun q hq => by have w884245 : w348806 w316019 p q := hq; unfold w348806 at w884245; exact w884245.1) hsep
  rw [hg] at hcard w795580
  set u := (w319538 ν A B D n)^[n + 1] δ with hu
  have w525843 : δ ≤ u := w577857 w435384 δ (n + 1)
  have hu1 : 1 ≤ u := by omega
  have hω : (w319538 ν A B D n)^[n + 2] δ = w319538 ν A B D n u := Function.iterate_succ_apply' _ _ _
  have w406998 : 1 ≤ w978905 ν A D n u := hu1.trans (w525143 u)
  have w247376 : w319538 ν A B D n u = w978905 ν A D n u ^ (w927159 B * 2 ^ (n + 10)) := rfl
  have hb1 : u ^ (n + 1) ^ 2 ≤ w319538 ν A B D n u := by
    rw [w247376]
    calc u ^ (n + 1) ^ 2 ≤ w978905 ν A D n u ^ (n + 1) ^ 2 := Nat.pow_le_pow_left (w525143 u) _
      _ ≤ w978905 ν A D n u ^ (w927159 B * 2 ^ (n + 10)) := Nat.pow_le_pow_right w406998
          ((v032406 n).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hb2 : (2 * A * D * u) ^ w927159 B ≤ w319538 ν A B D n u := by
    rw [w247376]
    have h1 : 2 * A * D * u ≤ w978905 ν A D n u := by
      unfold w978905
      have hu' : u ≤ ν (u ^ ex n ^ (n + 1)) := (Nat.le_self_pow (w714227 n) u).trans (hyp.le _)
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hu'
    calc (2 * A * D * u) ^ w927159 B ≤ w978905 ν A D n u ^ w927159 B := Nat.pow_le_pow_left h1 _
      _ ≤ w978905 ν A D n u ^ (w927159 B * 2 ^ (n + 10)) := Nat.pow_le_pow_right w406998
          (Nat.le_mul_of_pos_right _ (by positivity))
  rw [hω]
  unfold w133511
  refine ⟨hfin, hcard.trans hb1, fun q hq => ?_⟩
  have w884245 : w348806 w316019 p q := hq
  have hqp : q.IsPrime := by unfold w348806 at w884245; exact w884245.1
  have w877104 := w795580 q w884245
  obtain ⟨w672386, w245098⟩ := w885355 A B n u D K q hA hyp.abc hFG hu1 hqp w877104
  exact ⟨w744359 w877104 ((w435384 u)), fun i c hc hx => w193635 (w672386 i c hc hx) (by exact_mod_cast hb2),
    fun i k N h1 h2 => (w245098 i k N h1 h2).trans hb2⟩

end w510821
