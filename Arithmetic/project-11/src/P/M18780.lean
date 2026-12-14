import P.M22292

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial w439130 w735441

theorem w883853 {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * w857090 N q d t ≤ w040448 N q d t u ∧
    d * (w757562 N q d t + w857090 N q d t) ≤ w040448 N q d t u ∧
    d * (w757562 N q d t + w658495 N q d t + w857090 N q d t) + d * w189719 N (w401937 N q t) (w658495 N q d t) +
      d * w844545 N q d t ≤ w481135 N q d t u ∧
    d * ((N + 1) * w844545 N q d t) + d * (w757562 N q d t + w844545 N q d t) ≤ w481135 N q d t u ∧
    w844545 N q d t ≤ w040448 N q d t u ∧ w362988 N q t ≤ w040448 N q d t u ∧ 1 ≤ w040448 N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + w401937 N q t + w362988 N q t + w493496 N q d t + w757562 N q d t + w121947
      N q d t + w492922 N q t +
    w658495 N q d t + w844545 N q d t + w609865 N q d t u + w048044 N q d t u (d + 1) + w041529 N q d t u (d + 1) +
    w993189 N q d t + w016952 N q t + 10 := ⟨_, rfl⟩
  have hk : w040448 N q d t u = S ^ 8 := by rw [hS]; rfl
  have w058584 : w481135 N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have w639091 : 10 ≤ S := by omega
  have w790653 : N ≤ S := by omega
  have w317364 : d ≤ S := by omega
  have hTS : w757562 N q d t ≤ S := by omega
  have w868476 : w658495 N q d t ≤ S := by omega
  have w739943 : w844545 N q d t ≤ S := by omega
  have w351207 : w401937 N q t ≤ S := by omega
  have hrS : w362988 N q t ≤ S := by omega
  have hA1 : 1 ≤ w493496 N q d t := by unfold w493496; omega
  have w009678 : w757562 N q d t * (w121947 N q d t + 1) ≤ w609865 N q d t u := by
    unfold w609865
    have h1 : w757562 N q d t * (w121947 N q d t + 1) ≤
        2 * w757562 N q d t * (2 * w493496 N q d t * w121947 N q d t + 2 * w493496 N q d t) + w757562 N q d t +
          2 * w844545 N q d t * N := by
      have w984677 : w121947 N q d t ≤ 2 * w493496 N q d t * w121947 N q d t + 2 * w493496 N q d t := by
        have : w121947 N q d t ≤ w493496 N q d t * w121947 N q d t := Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : w757562 N q d t * (w121947 N q d t + 1) ≤
          w757562 N q d t * (2 * w493496 N q d t * w121947 N q d t + 2 * w493496 N q d t) + w757562 N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ w984677) _
      have w932243 : w757562 N q d t * (2 * w493496 N q d t * w121947 N q d t + 2 * w493496 N q d t) ≤
          2 * w757562 N q d t * (2 * w493496 N q d t * w121947 N q d t + 2 * w493496 N q d t) := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : w757562 N q d t * (w121947 N q d t + 1) + w658495 N q d t + w492922 N q t + w016952 N q t + 4 ≤
      S := by omega
  have w473490 : w857090 N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have w700477 : w189719 N (w401937 N q t) (w658495 N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : w244155 (w401937 N q t) (w658495 N q d t) = w844545 N q d t := rfl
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
    calc d * w857090 N q d t ≤ S * S ^ 4 := Nat.mul_le_mul w317364 w473490
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [w777850, w837323, w983546, w127583, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (w757562 N q d t + w857090 N q d t) ≤ S * (S + S ^ 4) := Nat.mul_le_mul w317364 (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [w777850, w837323, w983546, w127583, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [w058584, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (w757562 N q d t + w658495 N q d t + w857090 N q d t) ≤ S * (S + S + S ^ 4) :=
      Nat.mul_le_mul w317364 (by omega)
    have h2 : d * w189719 N (w401937 N q t) (w658495 N q d t) ≤ S * (4 * S * (S + 1) * (S + S + 1)) :=
      Nat.mul_le_mul w317364 w700477
    have h3 : d * w844545 N q d t ≤ S * S := Nat.mul_le_mul w317364 w739943
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [w777850, w837323, w983546, w127583, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [w058584, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * w844545 N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul w317364 (Nat.mul_le_mul (by omega) w739943)
    have h2 : d * (w757562 N q d t + w844545 N q d t) ≤ S * (S + S) := Nat.mul_le_mul w317364 (by omega)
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

theorem w198864 {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : w199037 p dep K (C c) =
    C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

theorem w900560 {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : w295913 N q d => (l, i)) (w947365 (N := N) (q := q) (d := d) R j)) =
      w700534 K (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j := by
  rw [w947365, w700534, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one,
      AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

theorem w249731 (w751357 : w411754) (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (hk : 1 ≤ w040448 N q d t u) :
    w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
            (C (M₀ : w080701.w702044 p) * w700534 (w080701.w702044 p)
                (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁ -
            X (w295913.g, i) * X (w295913.a, i)) ∈ w783971 p (w080701.w702044 p) (w401937 N q t + 1) (w040448 N q d t u)
              (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1)) ∧
    w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
            (C (M₀ : w080701.w702044 p) * (w700534 (w080701.w702044 p)
                (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₂ +
            C (w403562 : w080701.w702044 p) * w700534 (w080701.w702044 p)
                (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁) - X (w295913.g, i) * X
                    (w295913.v337716, i)) ∈ w783971 p (w080701.w702044 p) (w401937 N q t + 1) (w040448 N q d t u)
              (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1)) := by
  have key := fun x => w751357 N q d t u p R σ B w546357 M M₀ w403562 j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [w404638, w826097, w900560]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [w404638, w826097, w900560]

end w104043

section w279501
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem w591298 (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (hr1 : w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
        (C (M₀ : (w080701.w702044 p)) * w700534 (w080701.w702044 p)
            (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁ - X (w295913.g, i) * X (w295913.a, i)) ∈ w783971 p
                (w080701.w702044 p) (w401937 N q t + 1) (w040448 N q d t u)
          (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1)))
    (w367731 : w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
        (C (M₀ : (w080701.w702044 p)) * (w700534 (w080701.w702044 p)
            (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₂ + C (w403562 : (w080701.w702044 p)) * w700534
                (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁) -
        X (w295913.g, i) * X (w295913.v337716, i)) ∈ w783971 p (w080701.w702044 p) (w401937 N q t + 1) (w040448 N q d t u)
          (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1)))
    (h : MvPolynomial (Fin 2) (w080701.w702044 p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.g, i)) ^ δ *
            aeval ![w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.a, i)),
                w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.v337716, i))]
                        (w051846 (w403562 : (w080701.w702044 p)) h) -
      C (M₀ : (w080701.w702044 p)) ^ δ * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
          (w080701.w702044 p) (aeval ![w700534 (w080701.w702044 p)
              (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁,
                  w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₂] h) ∈
      w783971 p (w080701.w702044 p) (w401937 N q t + 1) (w040448 N q d t u)
          (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1)) * w271546 p
          (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, w198864] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, w198864, w198864] at w367731
  have w779527 : w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
      (aeval ![w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁,
          w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₂] h) =
      aeval ![w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
          (w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁),
              w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
                      (w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
        ((![w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁,
            w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₂] : Fin 2 →
                    MvPolynomial _ (w080701.w702044 p)) j)) =
        ![w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
            (w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁),
                w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
                        (w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₂)] := by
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
  have hX1 : ∀ l, w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X l) ∈ w271546 p
      (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) 1 1 :=
          fun l => w786542 (p := p) (K := (w080701.w702044 p)) (w401937 N q t) l
  refine w500730 _ (w755583 (b := 0) (c := (N : ℝ) + 1) _ _ _
      (by positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine w375598 _ le_rfl ?_
      show w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.g, i)) * w199037 p
          (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.a, i)) -
        C (M₀ : (w080701.w702044 p)) * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
            (w080701.w702044 p) (w700534 (w080701.w702044 p)
                (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁) ∈ _
      have e : w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
          (X (w295913.g, i)) * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
              (X (w295913.a, i)) -
          C (M₀ : (w080701.w702044 p)) * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
              (w080701.w702044 p) (w700534 (w080701.w702044 p)
                  (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁) =
          -(C (M₀ : (w080701.w702044 p)) * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
              (w080701.w702044 p) (w700534 (w080701.w702044 p)
                  (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁) - w199037 p
                  (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
                      (X (w295913.g, i)) * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
                          (w080701.w702044 p) (X (w295913.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine w375598 _ le_rfl ?_
      show w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
          (X (w295913.g, i)) * (w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
              (X (w295913.v337716, i)) -
          algebraMap (w080701.w702044 p) _ (w403562 : (w080701.w702044 p)) * w199037 p
              (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.a, i))) -
        C (M₀ : (w080701.w702044 p)) * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
            (w080701.w702044 p) (w700534 (w080701.w702044 p)
                (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₂) ∈ _
      have e : w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
          (X (w295913.g, i)) * (w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
              (X (w295913.v337716, i)) -
          algebraMap (w080701.w702044 p) _ (w403562 : (w080701.w702044 p)) * w199037 p
              (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.a, i))) -
          C (M₀ : (w080701.w702044 p)) * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
              (w080701.w702044 p) (w700534 (w080701.w702044 p)
                  (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₂) =
          -(C (M₀ : (w080701.w702044 p)) * (w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
              (w080701.w702044 p) (w700534 (w080701.w702044 p)
                  (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₂) + C
                  (w403562 : (w080701.w702044 p)) * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
                           (w080701.w702044 p) (w700534 (w080701.w702044 p)
                               (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁)) -
            w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
                    (X (w295913.g, i)) * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
                        (X (w295913.v337716, i))) +
          (w403562 : (w080701.w702044 p)) • (C (M₀ : (w080701.w702044 p)) * w199037 p
                   (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
                       (w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁) -
            w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
                    (X (w295913.g, i)) * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
                        (X (w295913.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem w367731) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.g, i)) * w199037 p
          (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.a, i)) ∈ _
      exact w333856 (w294710 (hX1 _) (hX1 _)) (by linarith)
    · show w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
          (X (w295913.g, i)) * (w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
              (X (w295913.v337716, i)) -
          algebraMap (w080701.w702044 p) _ (w403562 : (w080701.w702044 p)) * w199037 p
              (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact w333856 (w294710 (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _))))
          (by linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (w080701.w702044 p)) * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
          (w080701.w702044 p) (w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁) ∈ _
      exact w333856 (w294710 (w879107 le_rfl _) (w532865 (w401937 N q t) N _ j₁))
          (by linarith)
    · show C (M₀ : (w080701.w702044 p)) * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
          (w080701.w702044 p) (w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₂) ∈ _
      exact w333856 (w294710 (w879107 le_rfl _) (w532865 (w401937 N q t) N _ j₂))
          (by linarith)

end w279501

theorem w304428 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
    {ω : ι → ℝ}
    {x y : ℝ} {Q : v129527 K dep} (hQ : Q ∈ w360719 p dep K ω x) (h : y ≤ x) : Q ∈ w360719 p dep K ω y :=
  w910113.2 fun a ha => h.trans (w910113.1 hQ a ha)

theorem w636050 {p : ℕ} [Fact p.Prime] {N q d : ℕ} {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (i : Fin d)
    (f : Fin q) (h : (σ i (B f).det).coeff 0 ≠ 0) : (w634090 p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [w634090, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (w080701.w702044 p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2

theorem w244721 {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {K : Type} [Field K]
    (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    w199037 p dep K (aeval f h) = aeval (fun j => w199037 p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem w829986 {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]
    (hN : 2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (w546357 : Fin d → Fin q)
    (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (w885552 : w411754)
    (w578897 : 1 ≤ w040448 N q d t u) (h : Fin d → MvPolynomial (Fin 2) (w080701.w702044 p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ w844545 N q d t) {δ₁ : ℝ}
    (w036682 : ∏ i, w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
        (X (w295913.v034202, i)) ^ w757562 N q d t * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
            (w080701.w702044 p) (aeval ![w700534 (w080701.w702044 p)
                (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁,
                    w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₂] (h i)) ∈
      (w556826 p N q d σ (w401937 N q t + 1) (w040448 N q d t u) (w404638 N q d t R B w546357 M M₀ w403562 j₁ j₂)
          (w414595 N q d t c h') (w345651 N q d t u h') (w055593 N q d t u) 1 ⊔ w783971 p (w080701.w702044 p)
              (w401937 N q t + 1) (w040448 N q d t u)
          (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1))) * w271546 p
          (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) 1 δ₁) :
    w261256 p N q d t * w762726 p N q d t (fun i => w051846 (w403562 : (w080701.w702044 p)) (h i)) ∈
      (w556826 p N q d σ (w401937 N q t + 1) (w040448 N q d t u) (w404638 N q d t R B w546357 M M₀ w403562 j₁ j₂)
          (w414595 N q d t c h') (w345651 N q d t u h') (w055593 N q d t u) 1 ⊔ w783971 p (w080701.w702044 p)
              (w401937 N q t + 1) (w040448 N q d t u)
          (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1))) * w271546 p
          (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) 1
        (max (δ₁ + d * w844545 N q d t) (0 + d * ((N + 1) * w844545 N q d t) +
            d * (w757562 N q d t + w844545 N q d t))) := by
  classical
  have w286148 := fun i => w249731 w885552 σ B w546357 M M₀ w403562 j₁ j₂ i w578897
  have hX1 : ∀ l, w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X l) ∈ w271546 p
      (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) 1 1 :=
          fun l => w786542 (p := p) (K := (w080701.w702044 p)) (w401937 N q t) l
  have w336326 : (0 : ℝ) ≤ w844545 N q d t := Nat.cast_nonneg _
  have w404670 : (0 : ℝ) ≤ w757562 N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have w407098 : ∀ i, (δ i : ℝ) ≤ w844545 N q d t := fun i => by exact_mod_cast hle i
  have w679729 : w261256 p N q d t = ∏ i, w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
      (X (w295913.v034202, i)) ^ w757562 N q d t * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
          (w080701.w702044 p) (X (w295913.g, i)) ^ w844545 N q d t := by
    simp only [w261256, map_prod, map_mul, map_pow]
  have w188036 : w762726 p N q d t (fun i => w051846 (w403562 : (w080701.w702044 p)) (h i)) =
      ∏ i, aeval (fun j => w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
          ((![X (w295913.a, i), X (w295913.v337716, i)] : Fin 2 → MvPolynomial _ (w080701.w702044 p)) j))
        (w051846 (w403562 : (w080701.w702044 p)) (h i)) := by
    simp only [w762726, map_prod, w244721]
  have eA : ∀ i, (fun j => w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
      ((![X (w295913.a, i), X (w295913.v337716, i)] : Fin 2 → MvPolynomial _ (w080701.w702044 p)) j)) =
      ![w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.a, i)),
          w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.v337716, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at w188036
  rw [w679729, w188036, ← Finset.prod_mul_distrib]
  have eT : ∀ i, w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
      (X (w295913.v034202, i)) ^ w757562 N q d t * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
          (w080701.w702044 p) (X (w295913.g, i)) ^ w844545 N q d t *
      aeval ![w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.a, i)),
          w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.v337716, i))]
                  (w051846 (w403562 : (w080701.w702044 p)) (h i)) =
      (w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
          (X (w295913.v034202, i)) ^ w757562 N q d t * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
              (w080701.w702044 p) (X (w295913.g, i)) ^ (w844545 N q d t - δ i)) *
      (w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.g, i)) ^ δ i *
        aeval ![w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.a, i)),
            w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.v337716, i))]
                    (w051846 (w403562 : (w080701.w702044 p)) (h i))) := by
    intro i
    have e : w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
        (X (w295913.g, i)) ^ w844545 N q d t =
        w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
                (X (w295913.g, i)) ^ (w844545 N q d t - δ i) * w199037 p
                (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.g, i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1 :=
      fun i => w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
          (X (w295913.g, i)) ^ δ i *
    aeval ![w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.a, i)),
        w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.v337716, i))]
                (w051846 (w403562 : (w080701.w702044 p)) (h i)) with hα
  set β : Fin d → v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1 :=
      fun i => C (M₀ : (w080701.w702044 p)) ^ δ i *
    w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
            (aeval ![w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁,
                w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₂] (h i)) with hβ
  set w047994 : Fin d → v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1 :=
      fun i => w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
          (X (w295913.v034202, i)) ^ w757562 N q d t *
    w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
            (X (w295913.g, i)) ^ (w844545 N q d t - δ i) with hP1
  have w970509 : ∀ i, α i ∈ w271546 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) 1
      (((N : ℝ) + 1) * w844545 N q d t) := by
    intro i
    have h1 := w206469 (p := p) (ω := 1)
        ![w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.a, i)),
            w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.v337716, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _)
          (w051846 (w403562 : (w080701.w702044 p)) (h i))
      (w376092 _ (hhom i)).totalDegree_le
    refine w333856 (w294710 (w187045 (w401937 N q t) _ (δ i)) h1) ?_
    nlinarith [w407098 i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have w675720 : ∀ i, β i ∈ w271546 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) 1
      (((N : ℝ) + 1) * w844545 N q d t) := by
    intro i
    have h1 := w206469 (p := p) (ω := 1)
        (fun j => w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
            ((![w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁,
                w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₂] :
      Fin 2 → MvPolynomial _ (w080701.w702044 p)) j)) (Nat.cast_nonneg (N - 1)) (fun j => by
        fin_cases j
        · show w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
              (w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁) ∈ _
          exact w532865 (p := p) (K := (w080701.w702044 p)) (w401937 N q t) N _ j₁
        · show w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
              (w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₂) ∈ _
          exact w532865 (p := p) (K := (w080701.w702044 p)) (w401937 N q t) N _ j₂) (h i)
              (hhom i).totalDegree_le
    rw [← w244721] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine w333856 (w294710 (w539713 (w879107 le_rfl (M₀ : (w080701.w702044 p))) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ w844545 N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (w407098 i) hN1 (Nat.cast_nonneg _) w336326
    nlinarith
  have hdiff := w207868 (w783971 p (w080701.w702044 p) (w401937 N q t + 1) (w040448 N q d t u)
      (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1))) α β 0
      (fun _ : Fin d => ((N : ℝ) + 1) * (w844545 N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) w336326)
    (fun i _ => w500730 _ (w591298 hN σ B w546357 M M₀ w403562 j₁ j₂ i (w286148 i).1 (w286148 i).2
        (h i) (hhom i))
      (by nlinarith [w407098 i]))
    (fun i _ => w970509 i) (fun i _ => w675720 i)
  have w261491 : ∏ i, w047994 i ∈ w271546 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) 1
      (∑ _i : Fin d, ((w757562 N q d t : ℝ) + w844545 N q d t)) :=
    w923681 _ _ _ fun i _ => w333856 (w294710 (w187045 (w401937 N q t) _ _)
      (w187045 (w401937 N q t) _ _)) (by
        have : ((w844545 N q d t - δ i : ℕ) : ℝ) ≤ w844545 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have w459056 : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [w459056] at w261491
  rw [w459056] at hdiff
  have e2 : (∏ i, w047994 i) * ∏ i, α i = (∏ i, w047994 i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : (w080701.w702044 p)) ^ δ i * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
          (w080701.w702044 p) (X (w295913.g, i)) ^ (w844545 N q d t - δ i))) *
        ∏ i, w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
            (X (w295913.v034202, i)) ^ w757562 N q d t *
          w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
                  (aeval ![w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁,
                      w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₂] (h i)) := by
    have : (∏ i, w047994 i) * ∏ i, β i = (∏ i, (C (M₀ : (w080701.w702044 p)) ^ δ i * w199037 p
        (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
            (X (w295913.g, i)) ^ (w844545 N q d t - δ i))) *
        ∏ i, w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
            (X (w295913.v034202, i)) ^ w757562 N q d t * w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
                (w080701.w702044 p) (aeval ![w700534 (w080701.w702044 p)
                    (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₁,
                        w700534 (w080701.w702044 p) (fun b j' => ((w295913.y b j' : w295913 N q d), i)) j₂]
                                (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact w398150 le_sup_right (w579604 (le_max_of_le_right (le_of_eq (by ring))))
      (w120390 _ w261491 hdiff)
  · have hQ : ∏ i, (C (M₀ : (w080701.w702044 p)) ^ δ i * w199037 p
        (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
            (X (w295913.g, i)) ^ (w844545 N q d t - δ i)) ∈
        w271546 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) 1
                (∑ _i : Fin d, (w844545 N q d t : ℝ)) :=
      w923681 _ _ _ fun i _ => w333856
          (w294710 (w539713 (w879107 le_rfl (M₀ : (w080701.w702044 p))) (δ i))
        (w187045 (w401937 N q t) _ _)) (by
          have : ((w844545 N q d t - δ i : ℕ) : ℝ) ≤ w844545 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [w459056] at hQ
    exact w500730 _ (w120390 _ hQ w036682) (le_max_left _ _)

end w403962.w560503.w338905
