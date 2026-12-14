import P.M92893
import P.M81211
section

noncomputable section
namespace w403962.w560503.w735441
open w439130
open w357961 w357961.w560388.w846893 MvPolynomial w439130

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem w333856 {x y : ℝ} {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω x) (h : x ≤
    y) : Q ∈ w271546 p dep K ω y :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w579604 {x y : ℝ} (h : x ≤ y) : w271546 p dep K ω x ≤ w271546 p dep K ω y := fun _ hQ =>
    w333856 hQ h

theorem w860551 : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  simpa using w539713 (Submodule.zero_mem (w271546 p dep K ω 0)) 0

theorem w879107 {x : ℝ} (hx : 0 ≤ x) (c : K) : (C c : v129527 K dep) ∈ w271546 p dep K ω x := by
  rw [← mul_one (C c : v129527 K dep), ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (w333856 w860551 hx)

theorem w626846 (x y : ℝ) : w271546 p dep K ω x * w271546 p dep K ω y ≤ w271546 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => w294710 ha hb

theorem w398150 {M M' N N' : Submodule K (v129527 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : v129527 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem w622983 (M : Submodule K (v129527 K dep)) {x y : ℝ} {P Q : v129527 K dep}
    (hP : P ∈ M * w271546 p dep K ω x) (hQ : Q ∈ w271546 p dep K ω y) : P * Q ∈ M * w271546 p dep K ω (x +
        y) := by
  have h1 : P * Q ∈ M * w271546 p dep K ω x * w271546 p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact w398150 le_rfl (w626846 x y) h1

theorem w120390 (M : Submodule K (v129527 K dep)) {x y : ℝ} {P Q : v129527 K dep}
    (hP : P ∈ w271546 p dep K ω x) (hQ : Q ∈ M * w271546 p dep K ω y) : P * Q ∈ M * w271546 p dep K ω (y +
        x) := by
  rw [mul_comm P Q]; exact w622983 M hQ hP

theorem w619949 (A B : Submodule K (v129527 K dep)) {x y : ℝ} {P Q : v129527 K dep}
    (hP : P ∈ A * w271546 p dep K ω x) (hQ : Q ∈ B * w271546 p dep K ω y) : P * Q ∈ (A *
        B) * w271546 p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * w271546 p dep K ω x * (B * w271546 p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact w398150 le_rfl (w626846 x y) h1

theorem w500730 (M : Submodule K (v129527 K dep)) {x y : ℝ} {P : v129527 K dep} (hP : P ∈ M * w271546 p
    dep K ω x)
    (h : x ≤ y) : P ∈ M * w271546 p dep K ω y :=
  w398150 le_rfl (w579604 h) hP

theorem w375598 (M : Submodule K (v129527 K dep)) {x : ℝ} (hx : 0 ≤ x) {P : v129527 K dep} (hP : P
    ∈ M) :
    P ∈ M * w271546 p dep K ω x := by
  simpa using Submodule.mul_mem_mul hP (w333856 (w860551 (p := p) (ω := ω)) hx)

theorem w923681 {α : Type} (S : Finset α) (f : α → v129527 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ w271546 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ w271546 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using w860551
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact w294710 (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem
        hi))

theorem w627239 {α : Type} [DecidableEq α] (M : Submodule K (v129527 K dep)) (A : α → Submodule K
    (v129527 K dep))
    (y : α → v129527 K dep) {a b c e β : ℝ} (w195375 : e + a ≤ β) (w117257 : b ≤ β) (w877520 : c ≤ β)
    (hA : ∀ i, A i ≤ w271546 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * w271546 p dep K ω a ⊔ M * w271546 p dep K ω b) (hc : ∀ i, y i ∈ w271546 p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ w271546 p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * w271546 p dep K ω (S.card * a) ⊔ M * w271546 p dep K ω (S.card *
        β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact w860551
    · have h1 : (1 : v129527 K dep) ∈ (1 : Submodule K (v129527 K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (w860551 (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨w615803, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => w333856 (w294710 (hA j hx) (w615803 hz)) (by
        push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, w838305, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨w223984, hy1, y2, hy2, w315725⟩ := Submodule.mem_sup.1 (hy j)
    have w442253 : x1 ∈ w271546 p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v w573381 => w294710 (w615803 hu) w573381) hx1
    have e1 : y j * (x1 + w838305) = w223984 * x1 + y2 * x1 + y j * w838305 := by rw [← w315725]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right
        ?_)) (Submodule.mem_sup_right ?_)
    · exact w500730 _ (w619949 _ _ hy1 hx1) (by push_cast; linarith)
    · exact w500730 _ (w622983 M hy2 w442253)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left w195375 hn])
    · exact w500730 _ (w120390 M (hc j) hx2) (by push_cast; nlinarith)

theorem w207868 {α : Type} [DecidableEq α] (M : Submodule K (v129527 K dep)) (x y : α → v129527 K dep)
    (b : ℝ) (c : α → ℝ) (S : Finset α) (hc : ∀ i ∈ S, 0 ≤ c i)
    (hxy : ∀ i ∈ S, x i - y i ∈ M * w271546 p dep K ω (b + c i))
    (hx : ∀ i ∈ S, x i ∈ w271546 p dep K ω (c i)) (hy : ∀ i ∈ S, y i ∈ w271546 p dep K ω (c i)) :
    ∏ i ∈ S, x i - ∏ i ∈ S, y i ∈ M * w271546 p dep K ω (b + ∑ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hS : ∀ i ∈ S, i ∈ insert j S := fun i hi => Finset.mem_insert_of_mem hi
    have w839087 : j ∈ insert j S := Finset.mem_insert_self _ _
    have ih' := ih (fun i hi => hc i (hS i hi)) (fun i hi => hxy i (hS i hi)) (fun i hi => hx i
        (hS i hi))
      (fun i hi => hy i (hS i hi))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e1 : x j * ∏ i ∈ S, x i - y j * ∏ i ∈ S, y i =
        x j * (∏ i ∈ S, x i - ∏ i ∈ S, y i) + (x j - y j) * ∏ i ∈ S, y i := by ring
    rw [e1]
    refine add_mem ?_ ?_
    · exact w500730 _ (w120390 M (hx j w839087) ih') (by linarith)
    · exact w500730 _ (w622983 M (hxy j w839087)
        (w923681 S y c fun i hi => hy i (hS i hi))) (by linarith)

theorem w615887 (M : Submodule K (v129527 K dep)) {x y : v129527 K dep} {b c : ℝ} (hc0 : 0 ≤ c)
    (hxy : x - y ∈ M * w271546 p dep K ω b) (hx : x ∈ w271546 p dep K ω c) (hy : y ∈ w271546 p dep K ω c) (n :
        ℕ) :
    x ^ n - y ^ n ∈ M * w271546 p dep K ω (b + n * c) := by
  have key := w207868 M (fun _ : ℕ => x) (fun _ => y) b (fun _ => c) (Finset.range n)
    (fun _ _ => hc0) (fun _ _ => w500730 M hxy (by linarith)) (fun _ _ => hx) (fun _ _
        => hy)
  simpa [Finset.prod_const, Finset.card_range, Finset.sum_const, nsmul_eq_mul] using key

end degrees

section w382262
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem w755583 (M : Submodule K (v129527 K dep)) (x y : Fin 2 → v129527 K dep) {b c : ℝ} (hc : 0
    ≤ c)
    (hxy : ∀ j, x j - y j ∈ M * w271546 p dep K ω b) (hx : ∀ j, x j ∈ w271546 p dep K ω c)
    (hy : ∀ j, y j ∈ w271546 p dep K ω c) (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hδ : h.totalDegree ≤
        δ) :
    aeval x h - aeval y h ∈ M * w271546 p dep K ω (b + δ * c) := by
  classical
  rw [h.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, ← mul_sub, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have key := w207868 M (fun j => x j ^ s j) (fun j => y j ^ s j) b (fun j => (s j : ℝ)
      * c)
    Finset.univ (fun j _ => mul_nonneg (Nat.cast_nonneg _) hc)
    (fun j _ => w615887 M hc (hxy j) (hx j) (hy j) (s j)) (fun j _ => w539713 (hx j) (s j))
    (fun j _ => w539713 (hy j) (s j))
  refine w500730 M key ?_
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith

theorem w306198 {S : Type} [CommRing S] [Algebra K S] {h : MvPolynomial (Fin 2)
    K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (g : S) (v : Fin 2 → S) : aeval (fun j => g * v
        j) h = g ^ δ * aeval v h := by
  classical
  rw [h.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h1 := hh (mem_support_iff.1 hs)
  have h2 : ∑ j, s j = δ := by
    rw [← h1, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [h2]
  ring

def w051846 (j : K) (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - C j * X 0] h

theorem w128420 {S : Type} [CommRing S] [Algebra K S] (j : K) (h : MvPolynomial (Fin 2)
    K) (v : Fin 2 → S) :
    aeval v (w051846 j h) = aeval ![v 0, v 1 - algebraMap K S j * v 0] h := by
  rw [w051846, ← AlgHom.comp_apply, comp_aeval]
  have e : (fun i => aeval v ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) i)) =
      ![v 0, v 1 - algebraMap K S j * v 0] := by
    funext i
    fin_cases i <;> simp [Algebra.smul_def]
  rw [e]

theorem w793945 (j : K) {h : MvPolynomial (Fin 2) K} (hh : h ≠
    0) : w051846 j h ≠ 0 := by
  intro h0
  apply hh
  have e := congrArg (aeval (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K)) h0
  rw [w128420, map_zero] at e
  have e2 : (![(![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 0,
      (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 1 -
        algebraMap K (MvPolynomial (Fin 2) K) j * (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial
            (Fin 2) K) 0] :
        Fin 2 → MvPolynomial (Fin 2) K) = X := by
    funext i
    fin_cases i <;> simp [algebraMap_eq]
  rw [e2, aeval_X_left, AlgHom.id_apply] at e
  exact e

theorem w376092 (j : K) {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous
    δ) :
    (w051846 j h).IsHomogeneous δ := by
  have hg : ∀ i, ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K)
      i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · simpa using isHomogeneous_X K (0 : Fin 2)
    · have h1 : (C j * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
        simpa using (isHomogeneous_C (Fin 2) j).mul (isHomogeneous_X K (0 : Fin 2))
      simpa [sub_eq_add_neg] using (isHomogeneous_X K (1 : Fin 2)).add h1.neg
  have := hh.eval₂ (algebraMap K (MvPolynomial (Fin 2) K)) _ (fun r => isHomogeneous_C (Fin 2) r) hg
  rw [one_mul] at this
  rw [w051846, aeval_def]
  exact this

end w382262

section w427422
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem w786542 {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) (l : κ) :
    w199037 p (fun _ : κ => n + 1) K (X l) ∈ w271546 p (fun _ : κ => n + 1) K 1 1 := by
  simpa using w270500.w123060 (w952297 (p := p) (K := K) (dep := fun _ : κ => n + 1)
    (fun _ => by omega) (isHomogeneous_X K l))

theorem w187045 {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) (l :
    κ)
    (e : ℕ) : w199037 p (fun _ : κ => n + 1) K (X l) ^ e ∈ w271546 p (fun _ : κ => n + 1) K 1 e := by
  simpa using w539713 (w786542 (p := p) (K := K) n l) e

theorem w708688 (i : Fin d) (a : Fin (N - 1) → WittVector p (w080701.w702044 p))
    {P : v129527 (w080701.w702044 p) fun _ : Fin N => w907265 N q t + 1} {γ : ℝ} (hP : P ∈ w548977 p _ _ 1 γ) :
    ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) (w678172 p N q d t (w907265 N q t + 1) i
        a) P ∈
      w271546 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) 1 γ := by
  have hz : ∀ j, w548559.w265716 (w100584 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
      (w080701.w702044 p)
      (w907265 N q t + 1) Finset.univ) 1 (w907265 N q t) (w678172 p N q d t (w907265 N q t + 1) i a j) := by
    intro j
    refine w548559.w265716.v078602 fun b _ => ?_
    have h1 : w548559.w265716 (w100584 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
        (w080701.w702044 p)
        (w907265 N q t + 1) Finset.univ) 0 (w907265 N q t)
        (WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p)
          fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (a b)) := fun j' _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact w270500.w475253 _
    have h2 := w278581 (p := p) (K := w080701.w702044 p)
      (dep := fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (n := w907265 N q t +
          1) Finset.univ
      (w549288.y b j, i) (w907265 N q t)
    exact (h1.mul h2).v712382 (by simp)
  simpa using w270500.w435199 (fun _ => le_rfl) hz (w270500.w123060 hP)

theorem w129879 (i : Fin d) (a : Fin (N - 1) → WittVector p (w080701.w702044 p))
    {P : v129527 (w080701.w702044 p) fun _ : Fin N => w907265 N q t + 1} {γ : ℝ} (hP : P ∈ w548977 p _ _ 1 γ) :
    w657268 p N q d t (w907265 N q t + 1) i a P ∈
      w271546 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) 1 (w391680 N q d
              t + γ) :=
  w294710 (w187045 (w907265 N q t) _ _) (w708688 i a hP)

end w427422

section product
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem w877868 (hd : 1 ≤ d) (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)
    (c : Fin d → Fin N → ℝ) (h' : ℝ) {w878712 : ℝ} (hDs : 0 ≤ w878712)
    (w578897 : (d : ℝ) * w973357 N q d t ≤ w898457 N q d t u)
    (w053627 : (d : ℝ) * (w391680 N q d t + w973357 N q d t) ≤ w898457 N q d t u)
    (x r : Fin d → v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
    (hr1 : ∀ i, r i ∈ w271546 p _ _ 1 (w973357 N q d t))
    (w367731 : ∀ i, r i ∈ w271546 p _ _ (fun x => w183004 N q d t c h' x.1) (w311434 N q d t u h' 0 / d))
    (hxr : ∀ i, x i - r i ∈ w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
          (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1)) * w271546 p _ _ 1 (w973357 N q d t))
    (hxd : ∀ i, x i ∈ (Submodule.span (w080701.w702044 p) {w199037 p _ (w080701.w702044 p) (X (w549288.v054334, i))
        ^ w391680 N q d t} ⊔
        w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
          (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1))) * w271546 p _ _ 1 (w973357 N q d t))
    (hxg : ∀ i, x i ∈ w271546 p _ _ 1 (w391680 N q d t + w878712)) :
    ∏ i, x i ∈ (w998321 p N q d (w818331 N t) σ (w907265 N q t + 1) (w898457 N q d t u) (w313563 N q d t R B w546357
        M M₀ w403562 j₁ j₂)
          (w183004 N q d t c h') (w311434 N q d t u h') (w765310 N q d t u) 1 ⊔
        w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
          (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1))) *
        w271546 p _ _ 1 (d * (w391680 N q d t + w878712 + w973357 N q d t)) := by
  classical
  have w404670 : (0 : ℝ) ≤ w391680 N q d t := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ w973357 N q d t := Nat.cast_nonneg _
  have w579870 : (d : ℝ) ≠ 0 := by have : 0 < d := hd; positivity
  have hA : ∀ i : Fin d, Submodule.span (w080701.w702044 p)
      {w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
          (w549288.v054334, i)) ^ w391680 N q d t} ≤
        w271546 p _ _ 1 (w391680 N q d t : ℝ) := by
    intro i
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact w187045 (w907265 N q t) _ (w391680 N q d t)
  have hy : ∀ i, r i ∈ Submodule.span (w080701.w702044 p)
      {w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
          (w549288.v054334, i)) ^ w391680 N q d t} *
        w271546 p _ _ 1 (w973357 N q d t : ℝ) ⊔ (w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t
                u) (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1))) * w271546 p _ _ 1 (w973357 N q
                    d t : ℝ) := by
    intro i
    have h1 := hxd i
    rw [Submodule.sup_mul] at h1
    have e : r i = x i - (x i - r i) := by ring
    rw [e]
    exact sub_mem h1 (Submodule.mem_sup_right (hxr i))
  have key := (w627239 (w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u) (w825996 p N
      q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1))) _ r (a := (w973357 N q d t : ℝ)) (b := (w973357 N q
          d t : ℝ)) (c := (w973357 N q d t : ℝ)) (e := (w391680 N q d t : ℝ)) (β := (w391680 N q d t : ℝ) +
              (w973357 N q d t : ℝ)) le_rfl
    (by linarith) (by linarith) hA hy hr1 Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
  have w512847 : ∏ i, r i ∈ w998321 p N q d (w818331 N t) σ (w907265 N q t + 1) (w898457 N q d t u) (w313563 N q d t
      R B w546357 M M₀ w403562 j₁ j₂)
          (w183004 N q d t c h') (w311434 N q d t u h') (w765310 N q d t u) 1 := by
    simp only [w998321, null, bot_sup_eq, sup_bot_eq]
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, Submodule.mem_iInf _ |>.2 fun _ => ?_⟩
    · exact w333856 (w923681 _ _ (fun _ => (w973357 N q d t : ℝ)) fun i _ => hr1 i) (by
        simpa using w578897)
    · refine w333856 (w923681 _ _ (fun _ => w311434 N q d t u h' 0 / d) fun i _ => w367731 i) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp)
    · exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v w573381 =>
          Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (w579604 w578897 w573381))
        (Submodule.mul_le.2 fun u hu v w573381 =>
          Submodule.mul_mem_mul (Submodule.mem_sup_right hu) (w579604 w053627 w573381))) key
  have hdiff := w207868 (w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
      (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1))) x r 0 (fun _ => (w391680 N q d t : ℝ)
          + w878712 + (w973357 N q d t : ℝ)) Finset.univ (fun _ _ => by linarith)
    (fun i _ => w500730 _ (hxr i) (by linarith)) (fun i _ => w333856 (hxg i) (by
        linarith))
    (fun i _ => w333856 (hr1 i) (by linarith))
  have e : ∏ i, x i = (∏ i, x i - ∏ i, r i) + ∏ i, r i := by ring
  rw [e]
  refine add_mem ?_ ?_
  · exact w398150 le_sup_right (w579604 (le_of_eq (by
      rw [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))) hdiff
  · exact w375598 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      (Submodule.mem_sup_left w512847)

end product

section binary
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {d : ℕ}

theorem w526080 {w151962 : Type} (V : Submodule K (v129527 K dep)) (adm : w151962 → Prop) (ψ : Fin d → v129527 K
    dep)
    (x : Fin d → w151962 → v129527 K dep) (w767388 : Fin d → Set (MvPolynomial (Fin 2) K))
    (form : Fin d → MvPolynomial (Fin 2) K → v129527 K dep) {δ₀ b : ℝ}
    (h0 : ∀ ch : Fin d → w151962, (∀ i, adm (ch i)) → ∏ i, ψ i * x i (ch i) ∈ V * w271546 p dep K 1 δ₀)
    (w713276 : ∃ c, adm c) (w427748 : ∀ i (w768082 : Submodule K (v129527 K dep)), (∀ c, adm c → x i c ∈ w768082) →
      ∃ h ∈ w767388 i, form i h ∈ w768082 * w271546 p dep K 1 b) :
    ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i, h i ∈ w767388 i) ∧
      ∏ i, ψ i * form i (h i) ∈ V * w271546 p dep K 1 (δ₀ + d * b) := by
  classical
  have key : ∀ s : Finset (Fin d), ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i ∈ s, h i ∈ w767388 i) ∧
      ∀ ch : Fin d → w151962, (∀ i, adm (ch i)) →
        ∏ i, ψ i * (if i ∈ s then form i (h i) else x i (ch i)) ∈ V * w271546 p dep K 1 (δ₀ + s.card *
            b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, fun ch hch => by simpa using h0 ch hch⟩
    | insert j s hj ih =>
      obtain ⟨h, hg, hh⟩ := ih
      let f : (Fin d → w151962) → Fin d → v129527 K dep := fun ch i => if i ∈ s then form i (h
          i) else x i (ch i)
      let coef : (Fin d → w151962) → v129527 K dep := fun ch => ψ j * ∏ i ∈ Finset.univ.erase j, ψ i * f ch i
      have hsplit : ∀ (ch : Fin d → w151962) (z : v129527 K dep) (g : Fin d → v129527 K dep),
          (∀ i, i ≠ j → g i = f ch i) → g j = z → ∏ i, ψ i * g i = coef ch * z := by
        intro ch z g hgi w163131
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), w163131]
        have e : ∏ i ∈ Finset.univ.erase j, ψ i * g i = ∏ i ∈ Finset.univ.erase j, ψ i * f ch i :=
          Finset.prod_congr rfl fun i hi => by rw [hgi i (Finset.ne_of_mem_erase hi)]
        rw [e]
        simp only [coef]
        ring
      let w768082 : Submodule K (v129527 K dep) := ⨅ (ch : Fin d → w151962) (_ : ∀ i, adm (ch i)),
        (V * w271546 p dep K 1 (δ₀ + s.card * b)).comap (LinearMap.mulLeft K (coef ch))
      have hNN : ∀ c, adm c → x j c ∈ w768082 := by
        intro c hc
        refine Submodule.mem_iInf _ |>.2 fun ch => Submodule.mem_iInf _ |>.2 fun hch => ?_
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
        have h1 := hh (Function.update ch j c) fun i => by
          by_cases hi : i = j
          · subst hi; simpa using hc
          · rw [Function.update_of_ne hi]; exact hch i
        rwa [hsplit ch (x j c) (fun i => if i ∈ s then form i (h i) else x i (Function.update ch j
            c i))
          (fun i hi => by simp only [f, Function.update_of_ne hi]) (by simp [hj])] at h1
      obtain ⟨w410702, w940972, hjm⟩ := w427748 j w768082 hNN
      refine ⟨Function.update h j w410702, fun i hi => ?_, fun ch hch => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · simpa using w940972
        · have hij : i ≠ j := fun e => hj (e ▸ hi)
          rw [Function.update_of_ne hij]; exact hg i hi
      · rw [hsplit ch (form j w410702) _ (fun i hi => by
            by_cases his : i ∈ s
            · simp [f, his, Function.update_of_ne hi]
            · simp [f, his, hi]) (by simp)]
        have hle : w768082 * w271546 p dep K 1 b ≤
            (V * w271546 p dep K 1 (δ₀ + (insert j s).card * b)).comap (LinearMap.mulLeft K (coef
                ch)) := by
          refine Submodule.mul_le.2 fun n hn w hw => ?_
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
          have hn' := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hn ch) hch
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hn'
          refine w500730 _ (w622983 V hn' hw) ?_
          rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        exact hle hjm
  obtain ⟨h, hg, hh⟩ := key Finset.univ
  refine ⟨h, fun i => hg i (Finset.mem_univ i), ?_⟩
  obtain ⟨c0, hc0⟩ := w713276
  simpa using hh (fun _ => c0) fun _ => hc0
end binary

section pair
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem w206469 (x : Fin 2 → v129527 K dep) {c : ℝ} (hc : 0 ≤ c) (hx : ∀ j, x j ∈ w271546 p dep K ω c)
    (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hδ : h.totalDegree ≤ δ) : aeval x h ∈ w271546 p dep K ω (δ *
        c) := by
  classical
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (w333856 (w923681 _ _ (fun j => (s j : ℝ) * c)
    fun j _ => w539713 (hx j) (s j)) ?_)
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith

theorem w532865 [Fintype ι] [DecidableEq ι] (m N : ℕ) (y : Fin (N - 1) → Fin N → ι) (j :
    Fin N) :
    w199037 p (fun _ : ι => m + 1) K (w700534 K y j) ∈ w271546 p (fun _ : ι => m + 1) K 1 ((N - 1 : ℕ) :
            ℝ) := by
  have e : w199037 p (fun _ : ι => m + 1) K (w700534 K y j) = (-1) ^ (j : ℕ) *
      (Matrix.of fun b i : Fin (N - 1) => w199037 p (fun _ : ι => m + 1) K (X (y b (w539149 j
          i)))).det := by
    simp only [w700534, map_mul, map_pow, map_neg, map_one, AlgHom.map_det]
    congr 2
  rw [e]
  have h1 : ((-1) ^ (j : ℕ) : v129527 K fun _ : ι => m + 1) ∈ w271546 p _ K 1 0 := by
    simpa using w539713 (neg_mem (w860551 (p := p) (ω := (1 : ι → ℝ)) (dep := fun _ : ι => m +
        1)
      (K := K))) (j : ℕ)
  have h2 : (Matrix.of fun b i : Fin (N - 1) => w199037 p (fun _ : ι => m + 1) K (X (y b (w539149 j
      i)))).det ∈
      w271546 p _ K 1 ((N - 1 : ℕ) : ℝ) := by
    rw [Matrix.det_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [Units.smul_def]
    refine Submodule.smul_of_tower_mem _ _ ?_
    have := w923681 (p := p) (ω := 1) Finset.univ
      (fun i : Fin (N - 1) => (Matrix.of fun b i : Fin (N - 1) =>
        w199037 p (fun _ : ι => m + 1) K (X (y b (w539149 j i)))) (s i) i) (fun _ => 1)
      (fun i _ => w786542 (p := p) (K := K) m _)
    simpa using this
  simpa using w294710 h1 h2

end pair

end w403962.w560503.w735441
