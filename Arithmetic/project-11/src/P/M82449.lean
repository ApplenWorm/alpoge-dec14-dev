import P.M88134
import P.M61058
import P.M47878
import P.M38499
import P.M57126
section

noncomputable section
namespace w403962.w560503
open w439130
open w357961 w357961.w560388.w846893 MvPolynomial w439130

section w667821
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

private theorem w669605 (m N G : ℕ) {s γ : ℝ} (hG : (G : ℝ) ≤ s)
    {Q : v129527 K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ w610794 p K m N s) (hγ : Q ∈ w271546 p _ K 1 γ) :
    ∃ Q' : v129527 K fun _ : Fin (N + 1) => m + 1,
      Q = X ⟨(0, 0), Nat.succ_pos m⟩ ^ (p ^ m * G) * Q' ∧ Q' ∈ w271546 p _ K 1 (γ - G) := by
  classical
  set v₀ : v973332 fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩
  set s₀ : v174850 fun _ : Fin (N + 1) => m + 1 := Finsupp.single v₀ (p ^ m * G)
  have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hle : ∀ a ∈ Q.support, s₀ ≤ a := by
    intro a ha
    have h1 : s ≤ (a v₀ : ℝ) / (p : ℝ) ^ m := ((mem_restrictSupport_iff K).1 hQ) ha
    intro v
    by_cases w573381 : v = v₀
    · subst w573381
      simp only [s₀, Finsupp.single_eq_same]
      have h2 : ((p ^ m * G : ℕ) : ℝ) ≤ a v₀ := by
        push_cast
        rw [le_div_iff₀ w527694] at h1
        nlinarith
      exact_mod_cast h2
    · simp only [s₀]
      rw [Finsupp.single_apply, if_neg (fun h => w573381 h.symm)]
      exact Nat.zero_le _
  have w059454 : v957260 p 1 s₀ = G := by
    simp only [s₀, v957260, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, w269440]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    push_cast
    field_simp
    ring
  refine ⟨∑ a ∈ Q.support, monomial (a - s₀) (Q.coeff a), ?_, ?_⟩
  · rw [X_pow_eq_monomial, Finset.mul_sum]
    conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [monomial_mul, one_mul, add_tsub_cancel_of_le (hle a ha)]
  · rw [w606670]
    intro b hb
    obtain ⟨a, ha, hba⟩ : ∃ a ∈ Q.support, b = a - s₀ := by
      have := Finset.mem_of_subset (support_sum) hb
      simp only [Finset.mem_biUnion] at this
      obtain ⟨a, ha, hb'⟩ := this
      exact ⟨a, ha, Finset.mem_singleton.1 (support_monomial_subset hb')⟩
    have hsum : a = b + s₀ := by rw [hba, tsub_add_cancel_of_le (hle a ha)]
    have := (w606670.1 hγ) a ha
    rw [hsum, w763942, w059454] at this
    linarith
end w667821


section sub
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem w166390 {a b : ℝ} (h : a ≤ b) : w271546 p dep K 1 a ≤ w271546 p dep K 1 b :=
  fun _ hQ => w606670.2 fun c hc => (w606670.1 hQ c hc).trans h

private theorem w514702 (a b : ℝ) : w271546 p dep K 1 a * w271546 p dep K 1 b ≤ w271546 p dep K 1 (a +
    b) :=
  Submodule.mul_le.2 fun _ hx _ hy => w294710 hx hy

private theorem w689039 (v : v129527 K dep) (J : Submodule K (v129527 K dep)) {D D' : ℝ} (h : D ≤
    D') :
    Submodule.span K {v} * w271546 p dep K 1 D ⊔ J * w271546 p dep K 1 D ≤
      Submodule.span K {v} * w271546 p dep K 1 D' ⊔ J * w271546 p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (w166390 p h)) (mul_le_mul' le_rfl (w166390 p h))

omit [Fact p.Prime] in
private theorem w013754 (m : ℕ) (l : ι) :
    w199037 p (fun _ : ι => m + 1) K (X l) = X (w299630 m l) ^ p ^ m := by
  rw [w199037, aeval_X, Nat.add_sub_cancel]
  congr 1

private theorem w786542 (m : ℕ) (l : ι) : w199037 p (fun _ : ι => m + 1) K (X
    l) ∈ w271546 p _ K 1 1 := by
  rw [w013754, X_pow_eq_monomial, w606670]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), w268840]
end sub

section num
private theorem w558491 (N q d t : ℕ) :
    (w818331 N t + 1) * (w376178 N q d t + 1) + (w823957 N q t + 1) * w391680 N q d t * (1 + w823957 N q t *
        w710829 N q t) +
      w391680 N q d t ≤ w973357 N q d t := by
  unfold w973357
  have hr : w818331 N t + 1 ≤ w391680 N q d t := by
    unfold w391680
    nlinarith [Nat.zero_le ((4 * w907265 N q t + 3) * (w907265 N q t + 1) * (w818331 N t + 1)), Nat.zero_le
        (w907265
        N q t)]
  set T := w391680 N q d t
  set w398810 := w376178 N q d t
  set w648733 := w710829 N q t
  set x := w823957 N q t
  set e := w851471 N q d t
  set B := T * (e + 1) + w398810 + w648733 + x + 4 with hB
  have w703352 : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : w648733 + 1 ≤ B := by omega
  have w600512 : w398810 + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have w789047 : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (w818331 N t + 1) * (w398810 + 1) ≤ B ^ 3 * (w398810 + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans w703352).trans w789047)
  have h2 : (x + 1) * T * (1 + x * w648733) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * w648733 ≤ (x + 1) * (w648733 + 1) := by nlinarith
    have e2 : T * ((x + 1) * (w648733 + 1)) ≤ B * (B * B) := Nat.mul_le_mul w703352 (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * w648733) ≤ (x + 1) * (T * ((x + 1) * (w648733 + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := w703352.trans w789047
  calc (w818331 N t + 1) * (w398810 + 1) + (x + 1) * T * (1 + x * w648733) + T
      ≤ B ^ 3 * (w398810 + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (w398810 + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ w600512
    _ = B ^ 4 := by ring

private theorem w163328 (N q d t u : ℕ) : w376178 N q d t ≤ w898457 N q d t u := by
  unfold w898457
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

private theorem w241136 (N q d t u : ℕ) : 1 ≤ w898457 N q d t u := by
  unfold w898457
  exact Nat.one_le_pow _ _ (by omega)

private theorem w118744 (N q t : ℕ) (g : w111218 N q (w818331 N t)) : w598375 N q t g ≤ w710829 N
    q t := by
  unfold w598375 w710829
  have h : (∑ i, (g.2 i : ℕ)) ≤ N * w818331 N t := by
    calc (∑ i, (g.2 i : ℕ)) ≤ ∑ _i : Fin N, w818331 N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * w818331 N t := by simp
  calc w852908 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - w786239 N q ≤ w852908 N q t * ((∑ i, (g.2 i : ℕ)) -
         1) := Nat.sub_le _ _
    _ ≤ w852908 N q t * (N * w818331 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) h)
    _ = w852908 N q t * N * w818331 N t := by ring
end num


section rel
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

private theorem w557355 :
    w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X (w549288.v054334,
            i)) -
            w199037 p _ (w080701.w702044 p) (X (w549288.v034202, i)) *
              ∏ g : w111218 N q (w818331 N t), w199037 p _ (w080701.w702044 p) (X (w549288.u g,
                  i)) ^ w598375 N q t g ∈
      w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
        (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1)) := by
  have h := w040499 N q d t u p R σ B w546357 M M₀ w403562 j₁ j₂ (.inr (.inr (.inl
      1))) i (w241136 N q d t u)
  convert h using 1
  simp [w313563, w693312, map_sub, map_mul, map_prod, map_pow]

private theorem w956291 :
    (∑ g : w111218 N q (w818331 N t), w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
        (w080701.w702044 p)
        (X (w549288.A g, i)) * ∏ g' ∈ Finset.univ.erase g, w199037 p _ (w080701.w702044 p) (X (w549288.u g',
            i)) ^ w598375 N q t g') -
        C ((M : w080701.w702044 p) ^ w710829 N q t) ∈
      w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
        (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1)) := by
  have h := w040499 N q d t u p R σ B w546357 M M₀ w403562 j₁ j₂ (.inr (.inr (.inr (.inr 0)))) i
    (w241136 N q d t u)
  convert h using 1
  simp [w313563, w693312, w203002, map_sub, map_mul, map_prod, map_pow, map_sum]
end rel

section phi
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem w195296 (J : Submodule K (v129527 K dep)) {φ' ψ' V : v129527 K dep} {S D :
    ℝ} (T : ℕ) (hS : 0 ≤ S)
    (w526477 : 0 ≤ D) (hφ : φ' ∈ w271546 p dep K 1 1) (hψ : ψ' ∈ w271546 p dep K 1 1) (hV : V ∈ w271546 p dep K 1 S)
    (hrel : φ' - ψ' * V ∈ J) {Z : v129527 K dep}
    (w512847 : Z ∈ Submodule.span K {V ^ T} * w271546 p dep K 1 D ⊔ J * w271546 p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * w271546 p dep K 1 (D + T * (1 + S)) ⊔
      J * w271546 p dep K 1 (D + T * (1 + S)) := by
  have w404670 : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have w101686 : ψ' ^ T ∈ w271546 p dep K 1 T := by simpa using w539713 hψ T
  have w969259 : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ w271546 p dep K 1 (T * (1 +
      S)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : j < T := Finset.mem_range.1 hj
    have h1 := w294710 (w539713 hφ j) (w539713 (w294710 hψ hV) (T - 1 - j))
    refine w166390 p ?_ h1
    have w415066 : (j : ℝ) + ((T - 1 - j : ℕ) : ℝ) ≤ T := by
      have : j + (T - 1 - j) ≤ T := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ ((T - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiff : φ' ^ T - (ψ' * V) ^ T ∈ J * w271546 p dep K 1 (T * (1 + S)) := by
    rw [(geom_sum₂_mul φ' (ψ' * V) T).symm.trans (mul_comm _ _)]
    exact Submodule.mul_mem_mul hrel w969259
  have w477261 : Submodule.span K {(ψ' * V) ^ T} ≤
      Submodule.span K {φ' ^ T} ⊔ J * w271546 p dep K 1 (T * (1 + S)) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have e : (ψ' * V) ^ T = φ' ^ T - (φ' ^ T - (ψ' * V) ^ T) := by ring
    rw [SetLike.mem_coe, e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right hdiff)
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K {V ^ T} * w271546 p dep K 1 D ⊔ J * w271546 p
      dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * w271546 p dep K 1 (D + T * (1 + S)) ⊔ J * w271546 p dep K 1 (D + T * (1
          + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton, ←
        mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * w271546 p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * w271546 p dep K 1 (T * (1 + S))) * w271546 p dep K 1 D :=
            mul_le_mul' w477261 le_rfl
        _ = Submodule.span K {φ' ^ T} * w271546 p dep K 1 D ⊔
              J * (w271546 p dep K 1 (T * (1 + S)) * w271546 p dep K 1 D) := by
                  rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (w166390 p (by linarith))) (mul_le_mul'
              le_rfl ?_)
          refine (w514702 p _ _).trans (w166390 p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * w271546 p dep K 1 D) = J * (Submodule.span K {ψ' ^ T} *
        w271546 p dep K 1 D) := by
                rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * w271546 p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (w514702 p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact w101686
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (w166390 p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) w512847)
end phi


section type
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)

private theorem w055992 (i : Fin d) (g : w111218 N q (w818331 N t)) (a : Fin (N - 1) →
    WittVector p (w080701.w702044 p))
    (Q : v129527 (w080701.w702044 p) fun _ : Fin N => w907265 N q t + 1) :
    ev (w080701.w702044 p) _ (w050026 p N q d t σ B M i g a) Q =
      ev (w080701.w702044 p) _ (w700831 p N q d t M i g a)
        (ev (w080701.w702044 p) _ (w486480 p (w080701.w702044 p) (w907265 N q t) N fun k => (g.2 k : ℕ))
          (ev (w080701.w702044 p) _ (w258180 p (w080701.w702044 p) (w907265 N q t) N (w784456 p N q d σ B i
              g.1)) Q)) := by
  rw [w050026]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← w968919, ← w968919]

private theorem w397278 (i : Fin d) (g : w111218 N q (w818331 N t))
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) :
    ev (w080701.w702044 p) (fun _ : Fin (N + 1) => w907265 N q t + 1) (w700831 p N q d t M i g a)
        (X ⟨(0, 0), Nat.succ_pos (w907265 N q t)⟩) = X (w299630 (w907265 N q t) (w549288.u g, i)) := by
  refine (w695311 (K := w080701.w702044 p) (dep := fun _ : Fin (N + 1) => w907265 N q t + 1) _ _).trans ?_
  simp [w700831, w317477, w299630]

private theorem w242795 (i : Fin d) (s : Finset (w111218 N q (w818331 N t))) :
    (∏ g ∈ s, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
        (w549288.u g, i)) ^
        w598375 N q t g) ∈ w271546 p _ (w080701.w702044 p) 1 (∑ g ∈ s, (w598375 N q t g : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (w539713 (w786542 p (K := w080701.w702044 p) (ι := w549288 N q d (w818331 N t) × Fin
        d) (w907265 N q t)
      (w549288.v034202, i)) 0 :)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.sum_insert hg]
    have h := w539713 (w786542 p (K := w080701.w702044 p) (ι := w549288 N q d (w818331 N t) × Fin d)
        (w907265 N q t)
      (w549288.u g, i)) (w598375 N q t g)
    rw [mul_one] at h
    exact w294710 h ih

private theorem w802421 (w060663 : w909731) (hM : ¬ (p : ℤ) ∣ M)
    (w557112 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (a : Fin (N - 1) → WittVector p
        (w080701.w702044 p))
    (P : v129527 (w080701.w702044 p) fun _ : Fin N => w907265 N q t + 1) (γ : ℝ) (hP : P ∈ w548977 p _ _ 1 γ)
    (w528902 : 0 ≤ γ) (hγ : γ ≤ w898457 N q d t u)
    (w472461 : ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ w818331 N t) →
      ev (w080701.w702044 p) _ (w486480 p (w080701.w702044 p) (w907265 N q t) N e)
          (ev (w080701.w702044 p) _ (w258180 p (w080701.w702044 p) (w907265 N q t) N (w784456 p N q d σ B i
              f)) P) ∈
        w610794 p (w080701.w702044 p) (w907265 N q t) N ((w852908 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - w786239 N q) *
            w391680 N q d t +
          (w907265 N q t + 1) * (w818331 N t + 1)))
    (g : w111218 N q (w818331 N t)) :
    ev (w080701.w702044 p) _ (w678172 p N q d t (w907265 N q t + 1) i a) P ∈
      Submodule.span (w080701.w702044 p)
          {w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
              (w549288.u g, i)) ^
            (w598375 N q t g * w391680 N q d t)} * w271546 p _ _ 1 ((w818331 N t + 1) * (γ + 1)) ⊔
        w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
          (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1)) * w271546 p _ _ 1 ((w818331 N t + 1) *
              (γ + 1)) := by
  classical
  haveI : CharP (w080701.w702044 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (w080701.w702044 p)).injective p
  have hr0 : (0 : ℝ) ≤ (w818331 N t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (w818331 N t : ℝ) := Nat.cast_nonneg _
  have w704251 : P ∈ w271546 p _ (w080701.w702044 p) 1 γ := w606670.2 fun b hb => (w423200.1 hP b hb).le
  have hPx : ev (w080701.w702044 p) _ (w678172 p N q d t (w907265 N q t + 1) i
      a) P ∈ w271546 p _ (w080701.w702044 p) 1 γ := by
    have h := w278486 (fun _ : Fin N => w907265 N q t + 1)
      (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
      (w678172 p N q d t (w907265 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using w661582 p N q d t i a j hl) w704251
    simpa using h
  by_cases hG : w598375 N q t g = 0
  · rw [hG, zero_mul, pow_zero]
    refine Submodule.mem_sup_left ?_
    rw [← one_mul (ev (w080701.w702044 p) _ (w678172 p N q d t (w907265 N q t + 1) i a) P)]
    exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (w166390 p (by
        nlinarith) hPx)
  set e : Fin N → ℕ := fun k => (g.2 k : ℕ) with w878028
  have w687124 : ∀ k, e k ≤ w818331 N t := fun k => Nat.lt_succ_iff.1 (g.2 k).isLt
  have w415612 : w598375 N q t g = w852908 N q t * ((∑ k, e k) - 1) - w786239 N q := rfl
  have hsum : 1 ≤ ∑ k, e k := by
    by_contra h
    push_neg at h
    apply hG
    rw [w415612, Nat.lt_one_iff.1 h]
    simp
  have he0 : e ≠ 0 := by
    intro h
    rw [h] at hsum
    simp at hsum
  have w874173 : w786239 N q ≤ w852908 N q t * ((∑ k, e k) - 1) := by
    by_contra h
    push_neg at h
    exact hG (by rw [w415612]; omega)
  have w170034 : ((w598375 N q t g * w391680 N q d t : ℕ) : ℝ) =
      (w852908 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - w786239 N q) * w391680 N q d t := by
    rw [w415612, Nat.cast_mul, Nat.cast_sub w874173, Nat.cast_mul, Nat.cast_sub hsum]
    push_cast
    ring
  have hx : ev (w080701.w702044 p) _ (w678172 p N q d t (w907265 N q t + 1) i a) P =
      ev (w080701.w702044 p) _ (w050026 p N q d t σ B M i g a + w896612 p N q d t σ B w546357 M M₀ w403562 j₁
          j₂ i g a) P :=
    DFunLike.congr_fun (w480998 fun j => w486384 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ hM
        w557112 i g a j) P
  have hsplit := w456605 (k := w898457 N q d t u) P hP hγ hr0
    (w050026 p N q d t σ B M i g a) (w896612 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a)
    (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1)) (w869240 p N q d t σ B M i g a)
    (fun j l hl => w188264 p N q d t σ B M i g a j hl)
    (fun j l hl => w343885 p N q d t σ B M i g a j hl) (fun j => rfl)
  rw [hx, ← sub_add_cancel (ev (w080701.w702044 p) _ (w050026 p N q d t σ B M i g a +
    w896612 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a) P) (∑ I ∈ (w073250 p _ (w080701.w702044 p) P).support
        with v957260 p 1 I < 1,
      ev (w080701.w702044 p) _ (w050026 p N q d t σ B M i g a) (D p (w080701.w702044 p) I P) *
        ev (w080701.w702044 p) _ (w896612 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (w166390 p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : v957260 p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ v957260 p 1 I := w073840 (fun _ => zero_le_one) I
  have w052602 := w060663 p (w080701.w702044 p) N (w818331 N t) (w907265 N q t) 1 (w784456 p N q d σ B i g.1) e P _
    (w941220 (p := p) (N := N) (q := q) (d := d) σ B w557112 i g.1) w687124 (w472461 g.1
        e he0 w687124) I
    (by exact_mod_cast hI1.le)
  have w955860 : ev (w080701.w702044 p) _ (w486480 p (w080701.w702044 p) (w907265 N q t) N e)
      (ev (w080701.w702044 p) _ (w258180 p (w080701.w702044 p) (w907265 N q t) N (w784456 p N q d σ B i g.1))
        (D p (w080701.w702044 p) I P)) ∈
      w610794 p (w080701.w702044 p) (w907265 N q t) N ((w598375 N q t g * w391680 N q d t : ℕ) : ℝ) := by
    rw [w170034]
    convert w052602 using 2
    push_cast
    ring
  have w382668 := w098278 (p := p) (N := N) (t := t) (w907265 N q t) e w687124 (w784456 p N q d
      σ B i g.1)
    (w606670.2 fun b hb => (w423200.1 (w168005 I hP) b hb).le)
  obtain ⟨Q', hQ', w370584⟩ := w669605 p (w907265 N q t) N (w598375 N q t g *
      w391680 N q d t)
    le_rfl w955860 w382668
  have hbase : ev (w080701.w702044 p) _ (w050026 p N q d t σ B M i g a) (D p (w080701.w702044 p) I P) =
      w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X (w549288.u
              g, i)) ^
              (w598375 N q t g * w391680 N q d t) *
        ev (w080701.w702044 p) _ (w700831 p N q d t M i g a) Q' := by
    rw [w055992, hQ', map_mul, map_pow, w397278, w013754, ← pow_mul]
  have w949057 : ev (w080701.w702044 p) _ (w700831 p N q d t M i g a) Q' ∈
      w271546 p _ (w080701.w702044 p) 1 ((w818331 N t + 1) * γ) := by
    have h := w278486 (fun _ : Fin (N + 1) => w907265 N q t + 1)
      (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w700831 p N q d t M i g
          a) zero_le_one
      (fun k l hl => by simpa using w646626 p N q d t M i g a k hl) w370584
    refine w166390 p ?_ h
    have : (0 : ℝ) ≤ ((w598375 N q t g * w391680 N q d t : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have w686919 : ev (w080701.w702044 p) _ (w896612 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a) (monomial I 1) ∈
      w271546 p _ (w080701.w702044 p) 1 (w818331 N t + 1) := by
    have w295639 : (monomial I (1 : w080701.w702044 p)) ∈ w271546 p (fun _ : Fin N => w907265 N q t +
        1) (w080701.w702044 p) 1
        (v957260 p 1 I) := w606670.2 fun b hb => by
            rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := w278486 (fun _ : Fin N => w907265 N q t + 1)
      (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w896612 p N q d t σ B w546357 M M₀ w403562
          j₁ j₂ i g a) hr0
      (fun j l hl => w270980 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a j hl) w295639
    exact w166390 p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact w166390 p (by nlinarith) (w294710 w949057 w686919)
end type


section top

theorem w819788 : w486887 := by
  intro w060663 N q d t u hN hd p _ hkp R _ σ B w546357 M M₀ w403562 j₁ j₂ hM w557112 i a P γ hP hγ w472461
  classical
  haveI : CharP (w080701.w702044 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (w080701.w702044 p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, w657268, map_zero, mul_zero]
    exact zero_mem _
  have w528902 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← w423200.1 hP b (mem_support_iff.2 hb)]
    exact w073840 (fun _ => zero_le_one) b
  have w369475 : γ ≤ w898457 N q d t u := hγ.trans (by exact_mod_cast w163328 N q d t u)
  have hr0 : (0 : ℝ) ≤ (w818331 N t : ℝ) := Nat.cast_nonneg _
  set J := w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
    (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1)) with w513829
  set D : ℝ := ((w818331 N t : ℝ) + 1) * (γ + 1) with hD
  have hPx : ev (w080701.w702044 p) _ (w678172 p N q d t (w907265 N q t + 1) i
      a) P ∈ w271546 p _ (w080701.w702044 p) 1 D := by
    have w704251 : P ∈ w271546 p _ (w080701.w702044 p) 1 γ := w606670.2 fun b hb => (w423200.1 hP b hb).le
    have h := w278486 (fun _ : Fin N => w907265 N q t + 1)
      (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
      (w678172 p N q d t (w907265 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using w661582 p N q d t i a j hl) w704251
    refine w166390 p ?_ h
    nlinarith
  have hc : ((M : w080701.w702044 p) ^ w710829 N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (w080701.w702044 p) p M).1 h)
  have h4 := w271430 p J
    (fun g => w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
        (w549288.u g, i)))
    (fun g => w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
        (w549288.A g, i)))
    (w598375 N q t) (w391680 N q d t) _ hc (fun g => w786542 p _ _) (fun g => w786542 p _ _)
    (w956291 p N q d t u σ B w546357 M M₀ w403562 j₁ j₂ i) hPx
    (fun g => w802421 p N q d t u σ B w546357 M M₀ w403562 j₁ j₂ w060663 hM w557112 i a P γ hP w528902
        w369475 w472461 g)
  rw [Nat.cast_sum] at h4
  have hS0 : (0 : ℝ) ≤ ∑ g : w111218 N q (w818331 N t), (w598375 N q t g : ℝ) :=
    Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
  have w008639 : (0 : ℝ) ≤ D + Fintype.card (w111218 N q (w818331 N t)) * w391680 N q d t *
      (1 + ∑ g : w111218 N q (w818331 N t), (w598375 N q t g : ℝ)) := by
    have hD0 : 0 ≤ D := mul_nonneg (by linarith) (by linarith)
    exact add_nonneg hD0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by
        linarith))
  have h5 := w195296 p J (w391680 N q d t) hS0 w008639 (w786542
      p _ _) (w786542 p _ _)
    (w242795 p N q d t i Finset.univ) (w557355 p N q d t u σ B w546357 M M₀
        w403562 j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine w689039 p _ _ ?_ h5
  have hcard : (Fintype.card (w111218 N q (w818331 N t)) : ℝ) = w823957 N q t := by
    simp [w111218, w823957, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have w886785 : ∑ g : w111218 N q (w818331 N t), (w598375 N q t g : ℝ) ≤ w823957 N q t * w710829 N q t := by
    calc ∑ g : w111218 N q (w818331 N t), (w598375 N q t g : ℝ) ≤ ∑ _g : w111218 N q (w818331 N t), (w710829
           N q t : ℝ) :=
          Finset.sum_le_sum fun g _ => by exact_mod_cast w118744 N q t g
      _ = w823957 N q t * w710829 N q t := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  have w473490 : (((w818331 N t + 1) * (w376178 N q d t + 1) + (w823957 N q t + 1) * w391680 N q d t *
      (1 + w823957 N q t * w710829 N q t) + w391680 N q d t : ℕ) : ℝ) ≤ w973357 N q d t := by
    exact_mod_cast w558491 N q d t
  push_cast at w473490
  rw [hcard, hD]
  have hT : (0 : ℝ) ≤ w391680 N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ w823957 N q t := Nat.cast_nonneg _
  have h1 : ((w818331 N t : ℝ) + 1) * (γ + 1) ≤ ((w818331 N t : ℝ) + 1) * (w376178 N q d t + 1) := by
    have : γ ≤ w376178 N q d t := hγ
    nlinarith
  have h2 : (w823957 N q t : ℝ) * w391680 N q d t * (1 + ∑ g : w111218 N q (w818331 N t), (w598375 N q t g
      : ℝ)) ≤
      w823957 N q t * w391680 N q d t * (1 + w823957 N q t * w710829 N q t) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn hT)
  have h3 : (w391680 N q d t : ℝ) * (1 + ∑ g : w111218 N q (w818331 N t), (w598375 N q t g : ℝ)) ≤
      w391680 N q d t * (1 + w823957 N q t * w710829 N q t) := mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith
end top

end w403962.w560503
