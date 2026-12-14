import P.M39105

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

variable {Ω : Type} [Field Ω] [Algebra w340002 Ω]

private lemma w460565 (v : w877358 Ω) (a : w340002) : v.1 (algebraMap w340002 Ω a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (v.2.2 a ha).le

private lemma w601855 (v : w877358 Ω) (z : ℤ) : v.1 (z : Ω) ≤ 1 := by
  simpa using w460565 v (z : w340002)

private lemma v245946 (v : w877358 Ω) {z : ℤ} (hz : z ≠ 0) : v.1 (z : Ω) = 1 := by
  simpa using v.2.2 (z : w340002) (by exact_mod_cast hz)

private lemma w402103 (v : w877358 Ω) {x : Ω} (hx : v.1 x ≤ 1) (P : w340002[X]) :
    v.1 (aeval x P) ≤ 1 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact v.1.map_add_le hp hq
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    calc v.1 (algebraMap w340002 Ω a) * v.1 x ^ n ≤ 1 * 1 ^ n := by gcongr; exact w460565 v a
      _ = 1 := by simp

private lemma w813211 (v : w877358 Ω) {u : Ω} (hu : u ≠ 0) : v.1 u = exp (-(-log (v.1 u))) := by
  rw [neg_neg, exp_log (by simpa using hu)]

private lemma w776545 {a x : ℤᵐ⁰} {e : ℕ} (he : 0 < e) (ha : a ≤ exp (-e : ℤ))
    (hx : x ≠ 0) : a * x < x := by
  calc a * x ≤ exp (-e : ℤ) * x := by gcongr
    _ = exp (-e + log x) := by rw [exp_add, exp_log hx]
    _ < exp (log x) := by rw [exp_lt_exp]; omega
    _ = x := exp_log hx

private lemma w314491 {x : ℤᵐ⁰} {n : ℤ} (h : x < exp n) : x ≤ exp (n - 1) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← exp_log hx] at h ⊢
    rw [exp_lt_exp] at h
    rw [exp_le_exp]; omega

private lemma w492018 (v : w877358 Ω) {e : ℕ} (he : 0 < e) (x : Ω) : v.1 ((e : Ω) * x) =
    v.1 x := by
  have h : v.1 (e : Ω) = 1 := by simpa using v245946 v (z := e) (by exact_mod_cast he.ne')
  rw [map_mul, h, one_mul]

private lemma v537254 (hL : w626652) (C : w569116 Ω) (v : w877358 Ω) {b : w340002} {e : ℕ}
    (w573381 : C.Over v b e)
    {ρ r : Ω} (hρ : ρ = (C.t - algebraMap w340002 Ω b) * r) (hr : v.1 r = 1) (hdr : v.1 (C.d r) ≤ 1)
    (E I : ℕ) (j : ℤ) {u : Ω} (hu : v.1 u = exp (-j)) :
    ∃ err : Ω, v.1 err < v.1 u ∧
      (e : Ω) * (E * ρ * C.d u + I * C.d ρ * u) = ((E * j + e * I : ℤ) : Ω) * r * u + err := by
  have hu0 : v.1 u ≠ 0 := by rw [hu]; exact exp_ne_zero
  have w463900 := hL Ω C v b e j u w573381 hu
  set τ := C.t - algebraMap w340002 Ω b with hτ
  have w224024 : C.d τ = 1 := by simp [hτ, C.w503969]
  have w672488 : C.d ρ = τ * C.d r + r := by
    rw [hρ, Derivation.leibniz, w224024, smul_eq_mul, smul_eq_mul, mul_one]
  refine ⟨r * ((E : ℤ) * ((e : Ω) * τ * C.d u - j * u)) + ((e * I : ℤ) : Ω) * τ * C.d r * u, ?_, ?_⟩
  · apply v.1.map_add_lt
    · rw [map_mul, map_mul, hr, one_mul]
      calc v.1 ((E : ℤ) : Ω) * v.1 ((e : Ω) * τ * C.d u - j * u) ≤
            1 * v.1 ((e : Ω) * τ * C.d u - j * u) := by
            gcongr; exact w601855 v _
        _ < v.1 u := by rw [one_mul]; exact w463900
    · rw [map_mul, map_mul, map_mul]
      apply w776545 w573381.1 _ hu0
      calc v.1 ((e * I : ℤ) : Ω) * v.1 τ * v.1 (C.d r) ≤ 1 * exp (-e : ℤ) * 1 := by
            gcongr
            · exact w601855 v _
            · exact w573381.2.le
        _ = exp (-e : ℤ) := by simp
  · rw [w672488, hρ]
    push_cast
    ring

private lemma w405602 (hL : w626652) (C : w569116 Ω) (v : w877358 Ω) {b : w340002} {e : ℕ}
    (w573381 : C.Over v b e)
    {ρ r : Ω} (hρ : ρ = (C.t - algebraMap w340002 Ω b) * r) (hr : v.1 r = 1) (hdr : v.1 (C.d r) ≤ 1)
    (E I : ℕ) (u : Ω) : v.1 (E * ρ * C.d u + I * C.d ρ * u) ≤ v.1 u := by
  by_cases hu : u = 0
  · simp [hu]
  obtain ⟨err, w032394, heq⟩ := v537254 hL C v w573381 hρ hr hdr E I _ (w813211 v hu)
  rw [← w492018 v w573381.1, heq]
  apply v.1.map_add_le _ w032394.le
  rw [map_mul, map_mul, hr, mul_one]
  calc v.1 _ * v.1 u ≤ 1 * v.1 u := by
        gcongr; simpa using w601855 v (E * -log (v.1 u) + e * I)
    _ = v.1 u := one_mul _

private lemma w547608 (hL : w626652) (C : w569116 Ω) (v : w877358 Ω) {b : w340002} {e : ℕ}
    (w573381 : C.Over v b e)
    {ρ r : Ω} (hρ : ρ = (C.t - algebraMap w340002 Ω b) * r) (hr : v.1 r = 1) (hdr : v.1 (C.d r) ≤ 1)
    (I : ℕ) (u : Ω) (hu : v.1 u = exp (I : ℤ)) : v.1 (e * ρ * C.d u + I * C.d ρ * u) < v.1 u := by
  obtain ⟨err, w032394, heq⟩ := v537254 hL C v w573381 hρ hr hdr e I (-I) (by rw [neg_neg]; exact hu)
  have h0 : ((e : ℤ) * -(I : ℤ) + e * I : ℤ) = 0 := by ring
  rw [h0, Int.cast_zero, zero_mul, zero_mul, zero_add] at heq
  rw [← w492018 v w573381.1, heq]
  exact w032394

private lemma v200390 (hL : w626652) (C : w569116 Ω) (v : w877358 Ω) {b : w340002} {e : ℕ}
    (w573381 : C.Over v b e)
    {ρ r : Ω} (hρ : ρ = (C.t - algebraMap w340002 Ω b) * r) (hr : v.1 r = 1) (hdr : v.1 (C.d r) ≤ 1)
    (E I : ℕ) (hI : 0 < I) (u : Ω) (hu1 : v.1 u ≤ 1) : v.1 (E * ρ * C.d u + I * C.d ρ * u) =
        v.1 u := by
  by_cases hu : u = 0
  · simp [hu]
  obtain ⟨err, w032394, heq⟩ := v537254 hL C v w573381 hρ hr hdr E I _ (w813211 v hu)
  have hj : 0 ≤ -log (v.1 u) := by
    have h : exp (log (v.1 u)) ≤ exp 0 := by
      rw [exp_log (show v.1 u ≠ 0 by simpa using hu), exp_zero]; exact hu1
    rw [exp_le_exp] at h; omega
  have hc : (E * -log (v.1 u) + e * I : ℤ) ≠ 0 := by
    have : (0 : ℤ) < e * I := by have := w573381.1; positivity
    have : (0 : ℤ) ≤ E * -log (v.1 u) := by positivity
    omega
  have w137697 : v.1 (((E * -log (v.1 u) + e * I : ℤ) : Ω) * r * u) = v.1 u := by
    rw [map_mul, map_mul, hr, v245946 v hc, one_mul, one_mul]
  rw [← w492018 v w573381.1, heq, v.1.map_add_eq_of_lt_left (by rw [w137697]; exact w032394), w137697]

private lemma w816950 {α : Type} (v : w877358 Ω) (f : Ω → α → Ω) (L : List α)
    (hf : ∀ p ∈ L, ∀ u, v.1 (f u p) ≤ v.1 u) (w : Ω) : v.1 (L.foldl f w) ≤ v.1 w := by
  induction L generalizing w with
  | nil => simp
  | cons p L ih =>
    rw [List.foldl_cons]
    exact (ih (fun q hq => hf q (List.mem_cons_of_mem _ hq)) _).trans (hf p (by simp) _)

private lemma w280146 {α : Type} (v : w877358 Ω) (f : Ω → α → Ω) (L : List α)
    (hf : ∀ p ∈ L, ∀ u, v.1 u ≤ 1 → v.1 (f u p) = v.1 u) (w : Ω) (hw : v.1 w ≤ 1) :
    v.1 (L.foldl f w) = v.1 w := by
  induction L generalizing w with
  | nil => simp
  | cons p L ih =>
    have h := hf p (by simp) w hw
    rw [List.foldl_cons, ih (fun q hq => hf q (List.mem_cons_of_mem _ hq)) _ (h ▸ hw), h]

private lemma w452315 (v : w877358 Ω) (f : Ω → ℕ × ℕ → Ω) (E : ℕ)
    (hf : ∀ (I : ℕ) u, 0 < I → v.1 u ≤ exp (I : ℤ) → v.1 (f u (E, I)) ≤ exp ((I : ℤ) - 1))
    (M : ℕ) (u : Ω) (h : v.1 u ≤ exp (M : ℤ)) :
    v.1 (((List.range M).map fun i => (E, M - i)).foldl f u) ≤ 1 := by
  induction M generalizing u with
  | zero => simpa using h
  | succ M ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldl_cons]
    have hc : ((fun i => (E, M + 1 - i)) ∘ Nat.succ) = fun i => (E, M - i) := by
      funext i; simp [Function.comp, Nat.add_sub_add_right]
    rw [hc]
    apply ih
    simpa using hf (M + 1) u (by omega) (by exact_mod_cast h)

theorem w542308 : w309656 := by
  intro hL Ω _ _ C v b e N M R w w573381 heN hR hR'
  obtain ⟨R₁, rfl⟩ : ∃ R₁, R = (X - Polynomial.C b) * R₁ :=
    ⟨_, (mul_divByMonic_eq_iff_isRoot.2 hR).symm⟩
  have hR₁ : R₁.eval b ≠ 0 := by simpa [derivative_mul] using hR'
  set τ := C.t - algebraMap w340002 Ω b with hτ
  have w509497 : v.1 τ < 1 := by
    rw [w573381.2, ← exp_zero, exp_lt_exp]; have := w573381.1; omega
  have ht : v.1 C.t ≤ 1 := by
    have : C.t = τ + algebraMap w340002 Ω b := by simp [hτ]
    rw [this]; exact v.1.map_add_le w509497.le (w460565 v b)
  have hρ : aeval C.t ((X - Polynomial.C b) * R₁) = τ * aeval C.t R₁ := by simp [hτ]
  have hr : v.1 (aeval C.t R₁) = 1 := by
    obtain ⟨Q, hQ⟩ : ∃ Q, R₁ - Polynomial.C (R₁.eval b) = (X - Polynomial.C b) * Q :=
      ⟨_, (mul_divByMonic_eq_iff_isRoot.2 (by simp)).symm⟩
    have h1 : aeval C.t R₁ = algebraMap w340002 Ω (R₁.eval b) + τ * aeval C.t Q := by
      have := congrArg (aeval C.t) hQ
      simp only [map_sub, map_mul, aeval_C, aeval_X] at this
      rw [← hτ] at this
      rw [← this]; ring
    rw [h1, v.1.map_add_eq_of_lt_left, v.2.2 _ hR₁]
    rw [v.2.2 _ hR₁, map_mul]
    calc v.1 τ * v.1 (aeval C.t Q) ≤ v.1 τ * 1 := by gcongr; exact w402103 v ht Q
      _ < 1 := by rw [mul_one]; exact w509497
  have hdr : v.1 (C.d (aeval C.t R₁)) ≤ 1 := by
    rw [Derivation.map_aeval, C.w503969, smul_eq_mul, mul_one]
    exact w402103 v ht _
  unfold w569116.v407508
  rw [hρ]
  constructor
  · intro hw
    obtain ⟨A, B, hAB⟩ := List.mem_iff_append.1
        (List.mem_range.2 (show e - 1 < N by have := w573381.1; omega))
    rw [hAB, List.flatMap_append, List.flatMap_cons, List.foldl_append, List.foldl_append]
    refine (w816950 v _ _ (fun (p : ℕ × ℕ) _ u => w405602 hL C v w573381 rfl hr hdr p.1 p.2 u)
        _).trans ?_
    apply w452315 v _ _ _ M _ ((w816950 v _ _
        (fun (p : ℕ × ℕ) _ u => w405602 hL C v w573381 rfl hr hdr p.1 p.2 u) _).trans hw)
    intro I u hI hu
    rw [show e - 1 + 1 = e by have := w573381.1; omega]
    rcases hu.lt_or_eq with hlt | heq
    · exact (w405602 hL C v w573381 rfl hr hdr e I u).trans (w314491 hlt)
    · exact w314491 ((w547608 hL C v w573381 rfl hr hdr I u heq).trans_eq heq)
  · intro hw
    apply w280146 v _ _ _ w hw
    intro p hp u hu
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨a, -, i, hi, rfl⟩ := hp
    exact v200390 hL C v w573381 rfl hr hdr _ _ (by simp; omega) u hu

end w403962.w578840
