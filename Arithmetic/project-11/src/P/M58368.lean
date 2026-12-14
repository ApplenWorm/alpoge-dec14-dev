import P.M60967

section
noncomputable section
namespace w403962.w560503
open w439130
open w357961 w357961.w560388.w846893 MvPolynomial w439130 w735441

private theorem w304428 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω
    : ι → ℝ}
    {x y : ℝ} {Q : v129527 K dep} (hQ : Q ∈ w360719 p dep K ω x) (h : y ≤ x) : Q ∈ w360719 p dep K ω y :=
  w910113.2 fun a ha => h.trans (w910113.1 hQ a ha)

private theorem w212983 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ} {x y : ℝ}
    {Q : v129527 K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ w610794 p K m N x) (h : y ≤
        x) : Q ∈ w610794 p K m N y := by
  rw [w610794, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => h.trans (hQ ha)

private theorem w711427 {p : ℕ} [Fact p.Prime] {N q d : ℕ} {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (i
        : Fin d)
    (f : Fin q) (h : (σ i (B f).det).coeff 0 ≠ 0) : (w784456 p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [w784456, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (w080701.w702044 p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2

private theorem w244721 {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {K : Type} [Field K]
    (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    w199037 p dep K (aeval f h) = aeval (fun j => w199037 p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem w829986 {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R] (hN :
    2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357
        : Fin d → Fin q)
    (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (w885552 : w917626)
    (w578897 : 1 ≤ w898457 N q d t u) (h : Fin d → MvPolynomial (Fin 2) (w080701.w702044 p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ w457337 N q d t) {δ₁ : ℝ}
    (w036682 : ∏ i, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p)
        (X (w549288.v034202, i)) ^ w391680 N q d t * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q
            t + 1) (w080701.w702044 p) (aeval ![w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' :
                w549288 N q d (w818331 N t)), i)) j₁, w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' :
                    w549288 N q d (w818331 N t)), i)) j₂] (h i)) ∈
      (w998321 p N q d (w818331 N t) σ (w907265 N q t + 1) (w898457 N q d t u) (w313563 N q d t R B w546357 M M₀ w403562
          j₁ j₂)
          (w183004 N q d t c h') (w311434 N q d t u h') (w765310 N q d t u) 1 ⊔ w783971 p (w080701.w702044
              p) (w907265 N q t + 1) (w898457 N q d t u)
          (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1))) * w271546 p (fun _ : w549288 N q d
              (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) 1 δ₁) :
    w136646 p N q d t * w275401 p N q d t (fun i => w051846 (w403562 : (w080701.w702044 p)) (h i)) ∈
      (w998321 p N q d (w818331 N t) σ (w907265 N q t + 1) (w898457 N q d t u) (w313563 N q d t R B w546357 M M₀ w403562
          j₁ j₂)
          (w183004 N q d t c h') (w311434 N q d t u h') (w765310 N q d t u) 1 ⊔ w783971 p (w080701.w702044
              p) (w907265 N q t + 1) (w898457 N q d t u)
          (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1))) * w271546 p (fun _ : w549288 N q d
              (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) 1
        (max (δ₁ + d * w457337 N q d t) (0 + d * ((N + 1) * w457337 N q d t) + d * (w391680 N q d t +
            w457337 N q d t))) := by
  classical
  have w286148 := fun i => w249731 w885552 σ B w546357 M M₀ w403562 j₁ j₂ i w578897
  have hX1 : ∀ l, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044
      p) (X l) ∈ w271546 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044
          p) 1 1 :=
              fun l => w735441.w786542 (p := p) (K := (w080701.w702044 p)) (w907265 N q t) l
  have w336326 : (0 : ℝ) ≤ w457337 N q d t := Nat.cast_nonneg _
  have w404670 : (0 : ℝ) ≤ w391680 N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have w407098 : ∀ i, (δ i : ℝ) ≤ w457337 N q d t := fun i => by exact_mod_cast hle i
  have w679729 : w136646 p N q d t = ∏ i, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
      1) (w080701.w702044 p) (X (w549288.v034202, i)) ^ w391680 N q d t * w199037 p (fun _ : w549288 N q d (w818331 N t) ×
          Fin d => w907265 N q t + 1) (w080701.w702044 p) (X (w549288.g, i)) ^ w457337 N q d t := by
    simp only [w136646, map_prod, map_mul, map_pow]
  have w188036 : w275401 p N q d t (fun i => w051846 (w403562 : (w080701.w702044 p)) (h i)) =
      ∏ i, aeval (fun j => w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
          (w080701.w702044 p) ((![X (w549288.a, i), X (w549288.v337716, i)] : Fin 2 → MvPolynomial _
              (w080701.w702044 p)) j))
        (w051846 (w403562 : (w080701.w702044 p)) (h i)) := by
    simp only [w275401, map_prod, w244721]
  have eA : ∀ i, (fun j => w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
      (w080701.w702044 p) ((![X (w549288.a, i), X (w549288.v337716, i)] : Fin 2 → MvPolynomial _ (w080701.w702044
          p)) j)) =
      ![w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
          (w549288.a, i)), w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
              1) (w080701.w702044 p) (X (w549288.v337716, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at w188036
  rw [w679729, w188036, ← Finset.prod_mul_distrib]
  have eT : ∀ i, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044
      p) (X (w549288.v034202, i)) ^ w391680 N q d t * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q
          t + 1) (w080701.w702044 p) (X (w549288.g, i)) ^ w457337 N q d t *
      aeval ![w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
          (w549288.a, i)), w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
              1) (w080701.w702044 p) (X (w549288.v337716, i))] (w051846 (w403562 : (w080701.w702044 p)) (h i)) =
      (w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
          (w549288.v034202, i)) ^ w391680 N q d t * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t
              + 1) (w080701.w702044 p) (X (w549288.g, i)) ^ (w457337 N q d t - δ i)) *
      (w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X (w549288.g,
          i)) ^ δ i *
        aeval ![w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
            (w549288.a, i)), w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
                1) (w080701.w702044 p) (X (w549288.v337716, i))] (w051846 (w403562 : (w080701.w702044 p)) (h
                    i))) := by
    intro i
    have e : w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
        (w549288.g, i)) ^ w457337 N q d t =
        w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                (w549288.g, i)) ^ (w457337 N q d t - δ i) * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d =>
                    w907265 N q t + 1) (w080701.w702044 p) (X (w549288.g, i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1 := fun
      i => w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
          (w549288.g, i)) ^ δ i *
    aeval ![w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
        (w549288.a, i)), w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044
            p) (X (w549288.v337716, i))] (w051846 (w403562 : (w080701.w702044 p)) (h i)) with hα
  set β : Fin d → v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1 := fun
      i => C (M₀ : (w080701.w702044 p)) ^ δ i *
    w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (aeval ![w700534
            (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N t)),
                i)) j₁, w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N t)),
                    i)) j₂] (h i)) with hβ
  set w047994 : Fin d → v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1 :=
      fun i => w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
          (w549288.v034202, i)) ^ w391680 N q d t *
    w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X (w549288.g,
            i)) ^ (w457337 N q d t - δ i) with hP1
  have w970509 : ∀ i, α i ∈ w271546 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
      1) (w080701.w702044 p) 1 (((N : ℝ) + 1) * w457337 N q d t) := by
    intro i
    have h1 := w735441.w206469 (p := p) (ω := 1) ![w199037 p
        (fun _ : w549288 N q d (w818331 N t) × Fin d =>
        w907265 N q t + 1) (w080701.w702044 p) (X (w549288.a, i)), w199037 p (fun _ : w549288 N q d (w818331 N t) ×
                Fin d => w907265 N q t + 1) (w080701.w702044 p) (X (w549288.v337716, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _) (w051846 (w403562 : (w080701.w702044 p)) (h
          i))
      (w376092 _ (hhom i)).totalDegree_le
    refine w333856 (w294710 (w187045 (w907265 N q t) _ (δ i)) h1) ?_
    nlinarith [w407098 i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have w675720 : ∀ i, β i ∈ w271546 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
      1) (w080701.w702044 p) 1 (((N : ℝ) + 1) * w457337 N q d t) := by
    intro i
    have h1 := w735441.w206469 (p := p) (ω := 1)
        (fun j => w199037 p (fun _ : w549288 N q d (w818331 N t) ×
        Fin d => w907265 N q t + 1) (w080701.w702044 p) ((![w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b
            j' : w549288 N q d (w818331 N t)), i)) j₁, w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' :
                w549288 N q d (w818331 N t)), i)) j₂] :
      Fin 2 → MvPolynomial _ (w080701.w702044 p)) j)) (Nat.cast_nonneg (N - 1)) (fun j => by
        fin_cases j
        · show w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044
            p) (w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N t)), i))
                j₁) ∈ _
          exact w532865 (p := p) (K := (w080701.w702044 p)) (w907265 N q t) N _ j₁
        · show w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044
            p) (w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N t)), i))
                j₂) ∈ _
          exact w532865 (p := p) (K := (w080701.w702044 p)) (w907265 N q t) N _ j₂) (h i) (hhom
              i).totalDegree_le
    rw [← w244721] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine w333856 (w294710 (w539713 (w879107 le_rfl (M₀ : (w080701.w702044 p))) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ w457337 N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (w407098 i) hN1 (Nat.cast_nonneg _) w336326
    nlinarith
  have hdiff := w207868 (w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
      (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1))) α β 0 (fun _ : Fin d => ((N : ℝ) +
          1) * (w457337 N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) w336326)
    (fun i _ => w500730 _ (w591298 hN σ B w546357 M M₀ w403562 j₁ j₂ i (w286148 i).1 (w286148 i).2
        (h i) (hhom i))
      (by nlinarith [w407098 i]))
    (fun i _ => w970509 i) (fun i _ => w675720 i)
  have w261491 : ∏ i, w047994 i ∈ w271546 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
      1) (w080701.w702044 p) 1 (∑ _i : Fin d, ((w391680 N q d t : ℝ) + w457337 N q d t)) :=
    w735441.w923681 _ _ _
        fun i _ => w333856 (w294710 (w187045 (w907265 N q t) _ _)
      (w187045 (w907265 N q t) _ _)) (by
        have : ((w457337 N q d t - δ i : ℕ) : ℝ) ≤ w457337 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have w459056 : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [w459056] at w261491
  rw [w459056] at hdiff
  have e2 : (∏ i, w047994 i) * ∏ i, α i = (∏ i, w047994 i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : (w080701.w702044 p)) ^ δ i * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265
          N q t + 1) (w080701.w702044 p) (X (w549288.g, i)) ^ (w457337 N q d t - δ i))) *
        ∏ i, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
            (w549288.v034202, i)) ^ w391680 N q d t *
          w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (aeval
                  ![w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N t)), i)) j₁,
                      w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N t)),
                              i)) j₂] (h i)) := by
    have : (∏ i, w047994 i) * ∏ i, β i = (∏ i, (C (M₀ : (w080701.w702044 p)) ^ δ i * w199037 p (fun _ : w549288 N
        q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X (w549288.g, i)) ^ (w457337 N q d t
            - δ i))) *
        ∏ i, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
            (w549288.v034202, i)) ^ w391680 N q d t * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q
                t + 1) (w080701.w702044 p) (aeval ![w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' :
                    w549288 N q d (w818331 N t)), i)) j₁, w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b
                        j' : w549288 N q d (w818331 N t)), i)) j₂] (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact w398150 le_sup_right (w579604 (le_max_of_le_right (le_of_eq (by ring))))
      (w120390 _ w261491 hdiff)
  · have hQ : ∏ i, (C (M₀ : (w080701.w702044 p)) ^ δ i * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d
      => w907265 N q t + 1) (w080701.w702044 p) (X (w549288.g, i)) ^ (w457337 N q d t - δ i)) ∈
        w271546 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) 1 (∑ _i :
                Fin d, (w457337 N q d t : ℝ)) :=
      w735441.w923681 _ _ _
          fun i _ => w333856 (w294710 (w539713 (w879107 le_rfl (M₀ :
          (w080701.w702044 p))) (δ i))
        (w187045 (w907265 N q t) _ _)) (by
          have : ((w457337 N q d t - δ i : ℕ) : ℝ) ≤ w457337 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [w459056] at hQ
    exact w500730 _ (w120390 _ hQ w036682) (le_max_left _ _)

theorem w350477 : w243023 := by
  intro w570170 w060663 w184031 w528978 w885552 w277716 hDiv
  intro N q d t u hN hd p _ hp R _ σ B w546357 M M₀ w403562 j₁ j₂ w610183 hj hM w140021 w557112 c h' hc hh'
  classical
  obtain ⟨n1, w570428, w074350, w809400, w748021, w962180, w676633⟩ := w883853 (N := N) (q := q) (d := d) (t := t) (u
      := u) hN hd
  have w404670 : (0 : ℝ) ≤ w391680 N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ w907265 N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ w818331 N t := Nat.cast_nonneg _
  have hr1 : 1 ≤ w818331 N t := Nat.one_le_iff_ne_zero.2 (by unfold w818331 w780044; positivity)
  have w737332 : (4 * w907265 N q t + 4) * (w907265 N q t + 1) * (w818331 N t + 1) ≤ w391680 N q d t := by
      unfold w391680; omega
  have hTm : ((4 * w907265 N q t + 4) * (w907265 N q t + 1) * (w818331 N t + 1) : ℝ) ≤ w391680 N q d t := by
      exact_mod_cast w737332
  have w216720 : (4 * w907265 N q t + 4 : ℝ) ≤ w391680 N q d t := by
    have h1 : 4 * w907265 N q t + 4 ≤ (4 * w907265 N q t + 4) * ((w907265 N q t + 1) * (w818331 N t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans w737332
  have w459353 : (w907265 N q t + 1) * (w907265 N q t + 2) ≤ w391680 N q d t := by
    have h1 : w907265 N q t + 2 ≤ (4 * w907265 N q t + 4) * (w818331 N t + 1) := by
      nlinarith only [hr1, Nat.zero_le (w907265 N q t), Nat.zero_le (w907265 N q t * w818331 N t)]
    have h2 : (w907265 N q t + 1) * (w907265 N q t + 2) ≤ (4 * w907265 N q t + 4) * (w907265 N q t + 1) * (w818331 N
        t + 1) :=
      calc _ ≤ (w907265 N q t + 1) * ((4 * w907265 N q t + 4) * (w818331 N t + 1)) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact h2.trans w737332
  have hb : 8 * (q + 1) * N ≤ 2 ^ w051587 N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hc' : 8 * (q + 1) * N * 2 ^ N * 2 ^ ((w051587 N q + 1) * N) ≤ 2 ^ w530183 N q := by
    have e : 2 ^ w530183 N q = 2 ^ w051587 N q * 2 ^ N * 2 ^ ((w051587 N q + 1) * N) := by
      rw [w530183, pow_add, pow_add]; ring
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
  choose P0 γ w995351 w556994 w607785 w966228 w934151 using fun i : Fin d =>
    w570170 p (w080701.w702044 p) N q (w818331 N t) (w051587 N q) (w530183 N q) (w852908 N q t) (w907265 N q t) (w391680 N q d
        t)
      (w784456 p N q d σ B i) (by omega) (lt_of_le_of_lt w962180 hp) hb hc' rfl w459353
  have hds : ∀ i, γ i ≤ w376178 N q d t := by
    intro i
    have e : ((w376178 N q d t : ℕ) : ℝ) = N * (w852908 N q t + 3 + (w051587 N q + 1 + 2 * w530183 N
        q)) * w391680 N q d t := by
      simp only [w376178, w786239]; push_cast; ring
    have := w607785 i
    rw [e]; linarith
  have w923469 : ∀ I : v174850 fun _ : Fin N => w907265 N q t + 1, 0 ≤ v957260 p 1 I :=
    fun I => w073840 (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : v174850 fun _ : Fin N => w907265 N q t + 1), v957260 p 1 I ≤ 4 * (w907265 N q t : ℝ) +
      3 → ∀ j,
      ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) (w258180 p (w080701.w702044 p) (w907265 N q t)
          N (w784456 p N q d σ B i f))
          (D p (w080701.w702044 p) I (P0 i)) ∈ w360719 p (fun _ : Fin N => w907265 N q t + 1) (w080701.w702044
              p) (w502878 {j}) (w852908 N q t * w391680 N q d t) := by
    intro i f I hI j
    exact w304428 (w184031 p (w080701.w702044 p) N _ _ (P0 i) _ _ (w711427 σ B i f (w557112 i f))
        (w966228 i f) I hI j) (by linarith)
  have w003287 : ∀ i f (I : v174850 fun _ : Fin N => w907265 N q t + 1), v957260 p 1 I ≤ 4 * (w907265 N q t : ℝ) + 3
      →
      ∀ (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ w818331 N t) →
      ev (w080701.w702044 p) _ (w486480 p (w080701.w702044 p) (w907265 N q t) N e)
          (ev (w080701.w702044 p) _ (w258180 p (w080701.w702044 p) (w907265 N q t) N (w784456 p N q d σ B i
              f)) (D p (w080701.w702044 p) I (P0 i))) ∈
        w610794 p (w080701.w702044 p) (w907265 N q t) N ((w852908 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - w786239 N q) *
            w391680 N q d t +
          (w907265 N q t + 1) * (w818331 N t + 1)) := by
    intro i f I hI e he hle
    have hI' : v957260 p 1 I ≤ ((4 * w907265 N q t + 3 : ℕ) : ℝ) := by push_cast; exact hI
    have h1 := w060663 p (w080701.w702044 p) N (w818331 N t) (w907265 N q t) (4 * w907265 N q t + 3) (w784456 p N q
        d σ
        B i f) e (P0 i) _
      (w711427 σ B i f (w557112 i f)) hle (w934151 i f e he hle) I hI'
    refine w212983 h1 ?_
    have hE : (1 : ℝ) ≤ ((∑ j, e j : ℕ) : ℝ) := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 he
      rw [Pi.zero_apply] at hj
      have : e j ≤ ∑ j, e j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact_mod_cast (by omega : 1 ≤ ∑ j, e j)
    have w874173 : (w786239 N q : ℝ) = w051587 N q + 2 * w530183 N q + 4 := by simp [w786239]
    rw [show ((4 * w907265 N q t + 3 : ℕ) : ℝ) = 4 * (w907265 N q t : ℝ) + 3 by push_cast; ring, w874173]
    nlinarith [mul_le_mul_of_nonneg_right hE w404670, hTm]
  have w313408 : ∀ i (I : v174850 fun _ : Fin N => w907265 N q t + 1) (a : Fin (N - 1) → WittVector p
      (w080701.w702044 p)),
      v957260 p 1 I ≤ 4 * (w907265 N q t : ℝ) + 3 →
      (∃ R' : v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1, R' ∈ w271546
          p _ _ 1 (w973357 N q d t) ∧
        R' ∈ w271546 p _ _ (fun x => w183004 N q d t c h' x.1) (w311434 N q d t u h' 0 / d) ∧
        w657268 p N q d t (w907265 N q t + 1) i a (D p (w080701.w702044 p) I (P0
                i)) - R' ∈ w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
          (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1)) * w271546 p _ _ 1 (w973357 N q d t)) ∧
      w657268 p N q d t (w907265 N q t + 1) i a (D p (w080701.w702044 p) I (P0 i)) ∈
        (Submodule.span (w080701.w702044 p) {w199037 p _ (w080701.w702044 p) (X (w549288.v054334, i)) ^ w391680 N q d
            t} ⊔ w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
          (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1))) * w271546 p _ _ 1 (w973357 N q d t) ∧
      w657268 p N q d t (w907265 N q t + 1) i a (D p (w080701.w702044 p) I (P0 i)) ∈
        w271546 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) 1 (w391680 N q
                d t + (w376178 N q d t : ℝ)) := by
    intro i I a hI
    have w214820 := w168005 I (w556994 i)
    have hγ' : γ i - v957260 p 1 I ≤ w376178 N q d t := by linarith [hds i, w923469 I]
    exact ⟨w277716 N q d t u hN hd p hp R σ B w546357 M M₀ w403562 j₁ j₂ w557112 c h' hc hh' i a _ _ w214820 hγ'
        (fun f j => hframe i f I hI j),
      hDiv w060663 N q d t u hN hd p hp R σ B w546357 M M₀ w403562 j₁ j₂ hM w557112 i a _ _ w214820 hγ'
        (fun f e he hle => w003287 i f I hI e he hle),
      w333856 (w129879 i a w214820) (by linarith [w923469 I])⟩
  choose R' hR1 w043364 w870891 using fun i I a hI => (w313408 i I a hI).1
  have w215903 : (d : ℝ) * w973357 N q d t ≤ w898457 N q d t u := by exact_mod_cast n1
  have w396551 : (d : ℝ) * (w391680 N q d t + w973357 N q d t) ≤ w898457 N q d t u := by exact_mod_cast w570428
  have w424931 : ∀ ch : Fin d → (v174850 (fun _ : Fin N => w907265 N q t + 1) × (Fin (N - 1) → WittVector p
      (w080701.w702044 p))),
      (∀ i, v957260 p 1 (ch i).1 ≤ 4 * (w907265 N q t : ℝ) + 3) →
      ∏ i, w657268 p N q d t (w907265 N q t + 1) i (ch i).2 (D p (w080701.w702044 p) (ch i).1 (P0 i)) ∈
        (w998321 p N q d (w818331 N t) σ (w907265 N q t + 1) (w898457 N q d t u) (w313563 N q d t R B w546357 M M₀ w403562
            j₁ j₂)
          (w183004 N q d t c h') (w311434 N q d t u h') (w765310 N q d t u) 1 ⊔ w783971 p (w080701.w702044
              p) (w907265 N q t + 1) (w898457 N q d t u)
          (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1))) * w271546 p (fun _ : w549288 N q d
              (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) 1 (d * (w391680 N q d t + (w376178 N
                  q d t : ℝ) + w973357 N q d t)) := by
    intro ch hch
    exact w877868 hd σ B w546357 M M₀ w403562 j₁ j₂ c h' (Nat.cast_nonneg _) w215903 w396551 _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => w043364 _ _ _ _)
      (fun i => w870891 _ _ _ _) (fun i => (w313408 i _ _ (hch i)).2.1) (fun i => (w313408 i _ _ (hch
          i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((w549288.y x.1 x.2 : w549288 N q d (w818331 N
          t)), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [w549288.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, w036682⟩ := w526080 (p := p) (dep := (fun _ : w549288 N q d (w818331 N t) × Fin d =>
      w907265 N q t + 1)) (K := (w080701.w702044 p)) (w998321 p N q d (w818331 N t) σ (w907265 N q t + 1) (w898457 N
              q d t u) (w313563 N q d t R B w546357 M M₀ w403562 j₁ j₂)
              (w183004 N q d t c h') (w311434 N q d t u h') (w765310 N q d t u) 1 ⊔ w783971 p (w080701.w702044
                  p) (w907265 N q t + 1) (w898457 N q d t u)
              (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1)))
    (fun ch : v174850 (fun _ : Fin N => w907265 N q t + 1) × (Fin (N - 1) → WittVector p (w080701.w702044 p))
        =>
      v957260 p 1 ch.1 ≤ 4 * (w907265 N q t : ℝ) + 3)
    (fun i => w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
        (w549288.v034202, i)) ^ w391680 N q d t)
    (fun i ch => ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) (w678172 p N q d t (w907265 N q
        t + 1) i ch.2)
      (D p (w080701.w702044 p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ w457337 N q d t})
    (fun i h => w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p)
        (aeval ![w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N t)), i)) j₁,
            w700534 (w080701.w702044 p) (fun b j' => ((w549288.y b j' : w549288 N q d (w818331 N t)), i)) j₂] h))
    (δ₀ := d * (w391680 N q d t + (w376178 N q d t : ℝ) + w973357 N q d t)) (b := w189719 N (w907265 N q t)
        (w376178 N q d t))
    (fun ch hch => w424931 ch hch) ⟨(0, 0), by
      simp only [v957260, Finsupp.support_zero, Finset.sum_empty, Finsupp.sum_zero_index, map_zero]
      positivity⟩
    (fun i w768082 hNN => by
      obtain ⟨hb, w375397, w156631, w514821, w445363, w367314⟩ := w528978 p (w080701.w702044 p) (w549288 N q d (w818331 N t) ×
          Fin d) N (w907265 N q t)
        (w376178 N q d t) (fun b j => ((w549288.y b j : w549288 N q d (w818331 N t)), i)) hN (hinj i)
        (lt_of_le_of_lt w748021 hp) (P0 i) (γ i) (w995351 i) (w556994 i) (hds i) w768082
        (fun a I hI => hNN (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨w156631, w375397, w514821, w445363⟩, w367314⟩)
  choose δ w797538 w649866 using fun i => (hG i).2
  refine ⟨fun i => w051846 (w403562 : (w080701.w702044 p)) (h i), δ,
    fun i => ⟨w793945 _ (hG i).1, w376092 _ (w797538 i), w649866 i⟩, ?_⟩
  have key := w829986 hN σ B w546357 M M₀ w403562 j₁ j₂ c h' w885552 w676633 h δ w797538 w649866 w036682
  refine w500730 _ key ?_
  have hn3 : ((d * (w391680 N q d t + w376178 N q d t + w973357 N q d t) + d * w189719 N (w907265 N q t)
      (w376178 N
      q d t) +
      d * w457337 N q d t : ℕ) : ℝ) ≤ w155098 N q d t u := by exact_mod_cast w074350
  have w520164 : ((d * ((N + 1) * w457337 N q d t) + d * (w391680 N q d t + w457337 N q d t) : ℕ) :
      ℝ) ≤ w155098 N q d t u := by
    exact_mod_cast w809400
  push_cast at hn3 w520164
  exact max_le (by linarith) (by linarith)

end w403962.w560503
