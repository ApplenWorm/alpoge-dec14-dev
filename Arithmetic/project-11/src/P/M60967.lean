import P.M91191
section

noncomputable section
namespace w403962.w560503
open w439130
open w357961 w357961.w560388.w846893 MvPolynomial w439130 w735441

theorem w883853 {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * w973357 N q d t ≤ w898457 N q d t u ∧
    d * (w391680 N q d t + w973357 N q d t) ≤ w898457 N q d t u ∧
    d * (w391680 N q d t + w376178 N q d t + w973357 N q d t) + d * w189719 N (w907265 N q t) (w376178 N q d
        t) +
      d * w457337 N q d t ≤ w155098 N q d t u ∧
    d * ((N + 1) * w457337 N q d t) + d * (w391680 N q d t + w457337 N q d t) ≤ w155098 N q d t u ∧
    w457337 N q d t ≤ w898457 N q d t u ∧ w818331 N t ≤ w898457 N q d t u ∧ 1 ≤ w898457 N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + w907265 N q t + w818331 N t + w493496 N q d t + w391680 N q d t +
      w851471 N q d t + w710829 N q t +
    w376178 N q d t + w457337 N q d t + w540520 N q d t u + w494067 N q d t u (d + 1) + w970884 N q d t u (d +
        1) +
    w951485 N q d t + w823957 N q t + 10 := ⟨_, rfl⟩
  have hk : w898457 N q d t u = S ^ 8 := by rw [hS]; rfl
  have w058584 : w155098 N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have w639091 : 10 ≤ S := by omega
  have w790653 : N ≤ S := by omega
  have w317364 : d ≤ S := by omega
  have hTS : w391680 N q d t ≤ S := by omega
  have w868476 : w376178 N q d t ≤ S := by omega
  have w739943 : w457337 N q d t ≤ S := by omega
  have w351207 : w907265 N q t ≤ S := by omega
  have hrS : w818331 N t ≤ S := by omega
  have hA1 : 1 ≤ w493496 N q d t := by unfold w493496; omega
  have w009678 : w391680 N q d t * (w851471 N q d t + 1) ≤ w540520 N q d t u := by
    unfold w540520
    have h1 : w391680 N q d t * (w851471 N q d t + 1) ≤
        2 * w391680 N q d t * (2 * w493496 N q d t * w851471 N q d t + 2 * w493496 N q d t) + w391680 N q d t +
          2 * w457337 N q d t * N := by
      have w984677 : w851471 N q d t ≤ 2 * w493496 N q d t * w851471 N q d t + 2 * w493496 N q d t := by
        have : w851471 N q d t ≤ w493496 N q d t * w851471 N q d t := Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : w391680 N q d t * (w851471 N q d t + 1) ≤
          w391680 N q d t * (2 * w493496 N q d t * w851471 N q d t + 2 * w493496 N q d t) + w391680 N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ w984677) _
      have w932243 : w391680 N q d t * (2 * w493496 N q d t * w851471 N q d t + 2 * w493496 N q d t) ≤
          2 * w391680 N q d t * (2 * w493496 N q d t * w851471 N q d t + 2 * w493496 N q d t) := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : w391680 N q d t * (w851471 N q d t + 1) + w376178 N q d t + w710829 N q t + w823957 N q t + 4 ≤ S
      := by omega
  have w473490 : w973357 N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have w700477 : w189719 N (w907265 N q t) (w376178 N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : w244155 (w907265 N q t) (w376178 N q d t) = w457337 N q d t := rfl
    unfold w189719
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 w790653) (by omega)) (by omega)
  have w777850 : 10 * S ^ 4 ≤ S ^ 5 := by rw [pow_succ' S 4]; exact Nat.mul_le_mul_right _ w639091
  have w837323 : 10 * S ^ 3 ≤ S ^ 4 := by rw [pow_succ' S 3]; exact Nat.mul_le_mul_right _ w639091
  have w983546 : 10 * S ^ 2 ≤ S ^ 3 := by rw [pow_succ' S 2]; exact Nat.mul_le_mul_right _ w639091
  have w127583 : 1000 * S ^ 5 ≤ S ^ 8 := by
    have h3 : 1000 ≤ S ^ 3 := by simpa using Nat.pow_le_pow_left w639091 3
    calc 1000 * S ^ 5 ≤ S ^ 3 * S ^ 5 := Nat.mul_le_mul_right _ h3
      _ = S ^ 8 := by ring
  have w496678 : S ≤ S ^ 8 := Nat.le_self_pow (by norm_num) S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]
    calc d * w973357 N q d t ≤ S * S ^ 4 := Nat.mul_le_mul w317364 w473490
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [w777850, w837323, w983546, w127583, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (w391680 N q d t + w973357 N q d t) ≤ S * (S + S ^ 4) := Nat.mul_le_mul w317364 (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [w777850, w837323, w983546, w127583, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [w058584, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (w391680 N q d t + w376178 N q d t + w973357 N q d t) ≤ S * (S + S + S ^ 4) :=
      Nat.mul_le_mul w317364 (by omega)
    have h2 : d * w189719 N (w907265 N q t) (w376178 N q d t) ≤ S * (4 * S * (S + 1) * (S + S +
        1)) :=
      Nat.mul_le_mul w317364 w700477
    have h3 : d * w457337 N q d t ≤ S * S := Nat.mul_le_mul w317364 w739943
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [w777850, w837323, w983546, w127583, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [w058584, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * w457337 N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul w317364 (Nat.mul_le_mul (by omega) w739943)
    have h2 : d * (w391680 N q d t + w457337 N q d t) ≤ S * (S + S) := Nat.mul_le_mul w317364 (by omega)
    have e : (S * ((S + 1) * S) + S * (S + S)) * 2 = 2 * S ^ 3 + 6 * S ^ 2 := by ring
    calc _ ≤ (S * ((S + 1) * S) + S * (S + S)) * 2 := Nat.mul_le_mul_right 2 (add_le_add h1 h2)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [w777850, w837323, w983546, w127583, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]; exact w739943.trans w496678
  · rw [hk]; exact hrS.trans w496678
  · rw [hk]; exact (by omega : 1 ≤ S).trans w496678

section w104043
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

omit [Fact p.Prime] in
private theorem w198864 {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : w199037 p dep K (C
    c) = C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

private theorem w414657 {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : w549288 N q d (w818331 N t) => (l, i)) (w316436 (N := N) (q := q) (d := d) (r₁
        := w818331 N t) R j)) =
      w700534 K (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N t)), i)) j := by
  rw [w316436, w700534, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one,
      AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

theorem w249731 (w751357 : w917626) (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (hk : 1 ≤ w898457 N q d t u) :
    w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (C (M₀ :
            w080701.w702044 p) * w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N
                t)), i)) j₁ -
            X (w549288.g, i) * X (w549288.a, i)) ∈ w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
              (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1)) ∧
    w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (C (M₀ :
            w080701.w702044 p) * (w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N
                t)), i)) j₂ +
            C (w403562 : w080701.w702044 p) * w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d
                (w818331 N t)), i)) j₁) - X (w549288.g, i) * X (w549288.v337716, i)) ∈ w783971 p (w080701.w702044 p) (w907265
                    N q t + 1) (w898457 N q d t u)
              (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1)) := by
  have key := fun x => w751357 N q d t u p R σ B w546357 M M₀ w403562 j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [w313563, w693312, w414657]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [w313563, w693312, w414657]

end w104043

section w279501
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem w591298 (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (hr1 : w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (C (M₀
        : (w080701.w702044 p)) * w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N
            t)), i)) j₁ - X (w549288.g, i) * X (w549288.a, i)) ∈ w783971 p (w080701.w702044 p) (w907265 N q t +
                1) (w898457 N q d t u)
          (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1)))
    (w367731 : w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (C (M₀
        : (w080701.w702044 p)) * (w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331
            N t)), i)) j₂ + C (w403562 : (w080701.w702044 p)) * w700534 (w080701.w702044 p) (fun b j' => ((w549288.y
                b j' : w549288 N q d (w818331 N t)), i)) j₁) -
        X (w549288.g, i) * X (w549288.v337716, i)) ∈ w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
          (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1)))
    (h : MvPolynomial (Fin 2) (w080701.w702044 p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X (w549288.g,
            i)) ^ δ *
            aeval ![w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                (w549288.a, i)), w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
                    1) (w080701.w702044 p) (X (w549288.v337716, i))] (w051846 (w403562 : (w080701.w702044 p)) h) -
      C (M₀ : (w080701.w702044 p)) ^ δ * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
          1) (w080701.w702044 p) (aeval ![w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q
              d (w818331 N t)), i)) j₁, w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d
                  (w818331 N t)), i)) j₂] h) ∈
      w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
          (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1)) * w271546 p (fun _ : w549288 N q d
              (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, w198864] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, w198864, w198864] at w367731
  have w779527 : w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (aeval
      ![w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N t)), i)) j₁, w700534
          (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N t)), i)) j₂] h) =
      aeval ![w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w700534
          (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N t)),
              i)) j₁), w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
                  1) (w080701.w702044 p) (w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q
                      d (w818331 N t)), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
        (w080701.w702044 p) ((![w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N
            t)), i)) j₁, w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N t)),
                i)) j₂] : Fin 2 → MvPolynomial _ (w080701.w702044 p)) j)) =
        ![w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w700534
            (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N t)),
                i)) j₁), w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
                    1) (w080701.w702044 p) (w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N
                        q d (w818331 N t)), i)) j₂)] := by
      funext j
      fin_cases j <;> rfl
    rw [e]
  rw [w128420, w779527, ← w306198 hh, ← w306198 hh]
  have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
    linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hX1 : ∀ l, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044
      p) (X l) ∈ w271546 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044
          p) 1 1 :=
              fun l => w735441.w786542 (p := p) (K := (w080701.w702044 p)) (w907265 N q t) l
  refine w500730 _ (w755583 (b := 0) (c := (N : ℝ) + 1) _ _ _ (by
      positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine w375598 _ le_rfl ?_
      show w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
          (w549288.g, i)) * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
              1) (w080701.w702044 p) (X (w549288.a, i)) -
        C (M₀ : (w080701.w702044 p)) * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
            1) (w080701.w702044 p) (w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d
                (w818331 N t)), i)) j₁) ∈ _
      have e : w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
          (w549288.g, i)) * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
              1) (w080701.w702044 p) (X (w549288.a, i)) -
          C (M₀ : (w080701.w702044 p)) * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
              1) (w080701.w702044 p) (w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d
                  (w818331 N t)), i)) j₁) =
          -(C (M₀ : (w080701.w702044 p)) * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t
              + 1) (w080701.w702044 p) (w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d
                  (w818331 N t)), i)) j₁) - w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t
                      + 1) (w080701.w702044 p) (X (w549288.g, i)) * w199037 p (fun _ : w549288 N q d (w818331 N t)
                          × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X (w549288.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine w375598 _ le_rfl ?_
      show w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
          (w549288.g, i)) * (w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
              (w080701.w702044 p) (X (w549288.v337716, i)) -
          algebraMap (w080701.w702044 p) _ (w403562 : (w080701.w702044 p)) * w199037 p (fun _ : w549288 N q d (w818331
              N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X (w549288.a, i))) -
        C (M₀ : (w080701.w702044 p)) * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
            1) (w080701.w702044 p) (w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d
                (w818331 N t)), i)) j₂) ∈ _
      have e : w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
          (w549288.g, i)) * (w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
              (w080701.w702044 p) (X (w549288.v337716, i)) -
          algebraMap (w080701.w702044 p) _ (w403562 : (w080701.w702044 p)) * w199037 p (fun _ : w549288 N q d (w818331
              N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X (w549288.a, i))) -
          C (M₀ : (w080701.w702044 p)) * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
              1) (w080701.w702044 p) (w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d
                  (w818331 N t)), i)) j₂) =
          -(C (M₀ : (w080701.w702044 p)) * (w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t
              + 1) (w080701.w702044 p) (w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d
                  (w818331 N t)), i)) j₂) + C (w403562 : (w080701.w702044 p)) * w199037 p (fun _ : w549288 N q d
                      (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w700534 (w080701.w702044 p)
                          (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N t)), i)) j₁)) -
            w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                    (w549288.g, i)) * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
                        1) (w080701.w702044 p) (X (w549288.v337716, i))) +
          (w403562 : (w080701.w702044 p)) • (C (M₀ : (w080701.w702044 p)) * w199037 p (fun _ : w549288 N q d (w818331 N
                   t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w700534 (w080701.w702044 p) (fun b j' =>
                       ((w549288.y b j' : w549288 N q d (w818331 N t)), i)) j₁) -
            w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                    (w549288.g, i)) * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
                        1) (w080701.w702044 p) (X (w549288.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem w367731) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
        (w549288.g, i)) * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
            1) (w080701.w702044 p) (X (w549288.a, i)) ∈ _
      exact w333856 (w294710 (hX1 _) (hX1 _)) (by linarith)
    · show w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
        (w549288.g, i)) * (w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
            (w080701.w702044 p) (X (w549288.v337716, i)) -
          algebraMap (w080701.w702044 p) _ (w403562 : (w080701.w702044 p)) * w199037 p (fun _ : w549288 N q d (w818331
              N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X (w549288.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact w333856 (w294710 (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _)))) (by
          linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (w080701.w702044 p)) * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
        1) (w080701.w702044 p) (w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N
            t)), i)) j₁) ∈ _
      exact w333856 (w294710 (w879107 le_rfl _) (w532865 (w907265 N q t) N _ j₁)) (by
          linarith)
    · show C (M₀ : (w080701.w702044 p)) * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
        1) (w080701.w702044 p) (w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N
            t)), i)) j₂) ∈ _
      exact w333856 (w294710 (w879107 le_rfl _) (w532865 (w907265 N q t) N _ j₂)) (by
          linarith)

end w279501

end w403962.w560503
