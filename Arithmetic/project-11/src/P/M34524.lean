import P.M14774
import P.M61058
section

noncomputable section
namespace w403962.w560503
open w439130
open w357961 w357961.w560388.w846893 MvPolynomial w439130

variable {p : ℕ} [Fact p.Prime]
section w071617
variable {K : Type} [Field K]

omit [Fact p.Prime] in
theorem w055527 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : v174850 dep} {l : ι}
    (h : ∀ v ∈ a.support, v.1.1 ≠ l) : w731930 p a l = 0 := by
  rw [w731930, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v w573381 => by rw [if_neg (h v w573381), smul_zero]

theorem w897228 {ι : Type} [Fintype ι] [DecidableEq ι] {n N : ℕ} {a : v174850 fun _ : ι => n}
    (u e : ι) (y : Fin N → ι) (w219420 : u ≠ e) (hy : ∀ k, y k ≠ u ∧ y k ≠ e) (hinj :
        Function.Injective y) {j : ℕ}
    (hs : ∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y) (h1 : w731930 p a u + w731930 p a e
        = p ^ j)
    (h2 : w731930 p a u + ∑ k, w731930 p a (y k) = p ^ j) (ω : ι → ℝ) (w850611 w410079 : ℝ) (w340484 : ∀ k, ω (y k) = w410079)
    (hu : ω u ≤ w850611) (he : ω e + w410079 ≤ w850611) : v957260 p ω a ≤ w850611 * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  rw [w723958]
  set S : Finset ι := insert u (insert e (Finset.univ.image y)) with hS
  have hsub : ∀ l ∉ S, w731930 p a l = 0 := fun l hl => w055527 fun v w573381 w013595 => hl (by
    rcases hs v w573381 with h | h | ⟨k, hk⟩
    · rw [← w013595, h]; exact Finset.mem_insert_self _ _
    · rw [← w013595, h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rw [← w013595, ← hk]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem y (Finset.mem_univ k))))
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun l _ hl => by rw [hsub l hl]; simp)]
  have hu' : u ∉ insert e (Finset.univ.image y) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    exact ⟨w219420, fun ⟨k, hk⟩ => (hy k).1 hk⟩
  have w681963 : e ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact fun ⟨k, hk⟩ => (hy k).2 hk
  rw [Finset.sum_insert hu', Finset.sum_insert w681963, Finset.sum_image (fun k _ k' _ h => hinj h)]
  simp only [w340484]
  have hsum : (∑ k, (w731930 p a (y k) : ℝ)) = w731930 p a e := by
    have : ∑ k, w731930 p a (y k) = w731930 p a e := by omega
    exact_mod_cast this
  have hsum' : ∑ k, w410079 * ((w731930 p a (y k) : ℝ) * p / (p : ℝ) ^ n) = w410079 * ((w731930 p a e : ℝ) * p / (p :
      ℝ) ^ n) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, hsum]
  rw [hsum']
  have hpj : (w731930 p a u : ℝ) + w731930 p a e = (p : ℝ) ^ j := by exact_mod_cast h1
  have hp : (0 : ℝ) < p / (p : ℝ) ^ n := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have w683248 : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = ((w731930 p a u : ℝ) + w731930 p a e) * (p / (p : ℝ) ^ n) := by
    rw [hpj, pow_succ]; ring
  rw [w683248]
  have hU : (0 : ℝ) ≤ w731930 p a u := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ w731930 p a e := Nat.cast_nonneg _
  have w456038 := mul_nonneg (mul_nonneg (sub_nonneg.2 hu) hU) hp.le
  have w475049 := mul_nonneg (mul_nonneg (sub_nonneg.2 he) hE) hp.le
  have e1 : ω u * ((w731930 p a u : ℝ) * p / (p : ℝ) ^ n) = ω u * (w731930 p a u : ℝ) * (p / (p : ℝ) ^
      n) := by ring
  have e2 : ω e * ((w731930 p a e : ℝ) * p / (p : ℝ) ^ n) = ω e * (w731930 p a e : ℝ) * (p / (p : ℝ) ^
      n) := by ring
  have w694113 : w410079 * ((w731930 p a e : ℝ) * p / (p : ℝ) ^ n) = w410079 * (w731930 p a e : ℝ) * (p / (p : ℝ) ^
      n) := by ring
  rw [e1, e2, w694113]
  nlinarith

theorem w587557 {m N : ℕ} (ω : Fin (N + 1) → ℝ) (k : Fin N) {j : ℕ} {a : v174850 fun _ : Fin (N
    + 1) => m + 1}
    (h0 : w731930 p a 0 = m * p ^ j) (hk : w731930 p a k.succ = p ^ j) (ho : ∀ k', k' ≠ k → w731930 p a k'.succ =
        0) :
    v957260 p ω a = (m * ω 0 + ω k.succ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
  rw [w723958, Fin.sum_univ_succ, Finset.sum_eq_single k (fun k' _ hk' => by
      rw [ho k' hk']; simp) (by simp),
    h0, hk]
  push_cast
  rw [pow_succ]
  ring

theorem w078473 {n N : ℕ} (ω : Fin N → ℝ) (b : v174850 fun _ : Fin N => n) :
    v957260 p ω b = ∑ k, ω k * v957260 p (w502878 {k}) b := by
  rw [w723958]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [w723958, Finset.sum_eq_single k (fun l _ hl => by simp [w502878, hl]) (by simp)]
  simp [w502878]

theorem w825008 {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (v : v973332 dep) :
    (X v : v129527 K dep) ∈ w271546 p dep K ω (ω v.1.1 * w269440 p v) := by
  rw [X, w606670]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), v957260, Finsupp.weight_single, one_smul]

theorem w640214 {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) (k : ℕ) :
    (X (⟨(l, 0), Nat.succ_pos m⟩ : v973332 fun _ : ι => m + 1) : v129527 K fun _ : ι => m + 1) ^ k ∈
      w271546 p (fun _ : ι => m + 1) K ω (k * (ω l / (p : ℝ) ^ m)) := by
  refine w688939 (le_of_eq ?_) (w539713 (w825008 ω _) k)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [w269440]
  field_simp
  ring

theorem w447312 {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) :
    w199037 p (fun _ : ι => m + 1) K (X l) ∈ w271546 p (fun _ : ι => m + 1) K ω (ω l) := by
  rw [w199037, aeval_X, w945139]
  refine w688939 (le_of_eq ?_) (w640214 m ω l (p ^ m))
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp
end w071617

section w483221
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem w593328 (hL : w772955) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p
    (w080701.w702044 p))
    (ω : w549288 N q d (w818331 N t) × Fin d → ℝ) (w579066 : ℝ) (wn : Fin N → ℝ) (h0 : ω (w549288.f670928 ρ, i) = w579066)
    (hn : ∀ k b, ω (w549288.n ρ k b, i) = wn k) :
    ∀ l : Fin (N + 1), ∀ j < w907265 N q t + 1, (w650828 p N q d t i ρ a l).coeff j ∈
      w271546 p _ (w080701.w702044 p) ω ((Fin.cases w579066 wn : Fin (N + 1) → ℝ) l *
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (w907265 N q t + 1))) := by
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · have hc : (w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p)
      (w549288.f670928 ρ, i)).coeff j =
        X ⟨((w549288.f670928 ρ, i), j), hj⟩ := by
      simp only [w317477, WittVector.coeff_mk, dif_pos hj]
      try rfl
    simp only [w650828, Fin.cases_zero]
    rw [hc]
    refine w688939 (le_of_eq ?_) (w825008 ω _)
    simp only [w269440, h0]
  · simp only [w650828, Fin.cases_succ]
    refine w606670.2 fun a' ha' => ?_
    obtain ⟨hs, hd⟩ := hL p (w080701.w702044 p) _ (w907265 N q t + 1) (Fin (N - 1)) a (fun b => (w549288.n ρ
        k b, i)) j hj a' ha'
    rw [w913505 ω (wn k) a' (fun v w573381 => by
        obtain ⟨b, hb⟩ := hs v w573381; rw [← hb, hn]), hd]

theorem w498312 (hL : w772955) (hR : w970549)
    (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357
        : Fin d → Fin q)
    (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p
        (w080701.w702044 p))
    (ω : w549288 N q d (w818331 N t) × Fin d → ℝ) (w850611 w410079 : ℝ) (hy : ∀ b j, ω (w549288.y b j, i) = w410079)
    (hu : ∀ k b, ω (w549288.n ρ k b, i) ≤ w850611) (he : ω (w549288.f670928 ρ, i) + w410079 ≤ w850611) :
    ∀ l : Fin (N + 1), ∀ j < w907265 N q t + 1, (w650449 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i ρ a
        l).coeff j ∈
      w271546 p _ (w080701.w702044 p) ω ((Fin.cases 0 (fun _ => w850611) : Fin (N + 1) → ℝ) l *
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (w907265 N q t + 1))) := by
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · simp only [w650449, w507187, w300491.map, Fin.cases_zero, map_zero, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  simp only [w650449, w300491.map, Fin.cases_succ, WittVector.map_coeff]
  refine w973251 ω (fun _ => w850611)
    {x | ∃ b, x = ((.inl (ρ, k, b) : w813276 N q d (w818331 N t)), i)} _ ?_ ?_ ?_
  · rintro _ ⟨b, rfl⟩ j' hj'
    rw [w048912]
    refine w606670.2 fun a' ha' => ?_
    have w219420 : ((w549288.n ρ k b : w549288 N q d (w818331 N t)), i) ≠ (w549288.f670928 ρ, i) := by simp
    have hy' : ∀ j : Fin N, ((w549288.y b j : w549288 N q d (w818331 N t)), i) ≠ (w549288.n ρ k b, i) ∧
        ((w549288.y b j : w549288 N q d (w818331 N t)), i) ≠ (w549288.f670928 ρ, i) := fun j => by simp
    have hinj : Function.Injective fun j : Fin N => ((w549288.y b j : w549288 N q d (w818331 N t)), i) :=
      fun j j' h => by simpa using h
    obtain ⟨hs, h1, h2⟩ := hR p (w080701.w702044 p) _ (w907265 N q t + 1) N (fun j => σ i (B (w546357 ρ) k j))
      (w549288.n ρ k b, i) (w549288.f670928 ρ, i) (fun j => (w549288.y b j, i)) w219420 hy' hinj j' hj' a' ha'
    exact w897228 _ _ _ w219420 hy' hinj hs h1 h2 ω w850611 w410079 (fun j => hy b j) (hu k b) he
  · refine w606670.2 fun a' ha' => ?_
    obtain ⟨_, hd⟩ := hL p (w080701.w702044 p) _ (w907265 N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : w813276 N q d (w818331 N t)), i)) j hj a' ha'
    rw [w913505 (fun _ => w850611) w850611 a' (fun _ _ => rfl), hd]
  · intro a' ha' v w573381
    obtain ⟨hs, _⟩ := hL p (w080701.w702044 p) _ (w907265 N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : w813276 N q d (w818331 N t)), i)) j hj a' ha'
    obtain ⟨b, hb⟩ := hs v w573381
    exact ⟨b, hb.symm⟩

theorem w986777 (hL : w772955) {m N : ℕ} (w201609 : Matrix (Fin N) (Fin N) (WittVector
    p (w080701.w702044 p)))
    {P : v129527 (w080701.w702044 p) fun _ : Fin N => m + 1} {D : ℝ} (hP : P ∈ w548977 p _ (w080701.w702044 p) 1
        D) :
    ev (w080701.w702044 p) (fun _ : Fin N => m + 1) (w258180 p (w080701.w702044 p) m N w201609) P ∈
      w548977 p _ (w080701.w702044 p) 1 D := by
  have h := w312919 (fun _ : Fin N => m + 1) (fun _ : Fin N => m + 1)
    (w258180 p (w080701.w702044 p) m N w201609) (c := 1) (fun l j hj => w423200.2 fun a ha => by
      obtain ⟨_, hd⟩ := hL p (w080701.w702044 p) (Fin N) (m + 1) (Fin N) (fun j => w201609 l j) id j hj a ha
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem w548514 (hS : w348946) {m N : ℕ} {P' : v129527 (w080701.w702044 p) fun _ : Fin N => m +
    1} {D : ℝ}
    (hP : P' ∈ w548977 p _ (w080701.w702044 p) 1 D) :
    ev (w080701.w702044 p) (fun _ : Fin N => m + 1) (w357467 p (w080701.w702044 p) m N) P' ∈
      w548977 p _ (w080701.w702044 p) 1 ((m + 1) * D) :=
  w312919 (fun _ : Fin N => m + 1) (fun _ : Fin (N + 1) => m + 1) (w357467 p
      (w080701.w702044 p) m N)
    (c := (m + 1 : ℝ)) (fun k j hj => w423200.2 fun a ha => by
      obtain ⟨h0, hk, ho⟩ := hS p (w080701.w702044 p) m N k j hj a ha
      rw [w587557 1 k h0 hk ho]
      simp) hP

theorem w801065 (hS : w348946) {m N : ℕ} (ω' : Fin (N + 1) → ℝ)
    {P' : v129527 (w080701.w702044 p) fun _ : Fin N => m + 1} {w858269 : ℝ}
    (hP : P' ∈ w271546 p _ (w080701.w702044 p) (fun k => (m : ℝ) * ω' 0 + ω' k.succ) w858269) :
    ev (w080701.w702044 p) (fun _ : Fin N => m + 1) (w357467 p (w080701.w702044 p) m N) P' ∈
      w271546 p _ (w080701.w702044 p) ω' w858269 :=
  w136639 ω' _ (w357467 p (w080701.w702044 p) m N) (fun k j hj => w606670.2 fun a ha => by
    obtain ⟨h0, hk, ho⟩ := hS p (w080701.w702044 p) m N k j hj a ha
    exact le_of_eq (w587557 ω' k h0 hk ho)) hP
end w483221

section low
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem w803192 (hL : w772955) (hR : w970549)
    (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357
        : Fin d → Fin q)
    (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p
        (w080701.w702044 p))
    (P : v129527 (w080701.w702044 p) fun _ : Fin N => w907265 N q t + 1)
    (ω : w549288 N q d (w818331 N t) × Fin d → ℝ) (w579066 : ℝ) (wn : Fin N → ℝ) (w850611 w410079 w017403 w858269 : ℝ)
    (h0 : ω (w549288.f670928 ρ, i) = w579066) (hn : ∀ k b, ω (w549288.n ρ k b, i) = wn k) (hy : ∀ b j, ω (w549288.y b
        j, i) = w410079)
    (hu : ∀ k, wn k ≤ w850611) (he : w579066 + w410079 ≤ w850611) (hWr : 0 ≤ w850611)
    (w159613 : ∀ l, w017403 ≤ (Fin.cases w579066 wn : Fin (N + 1) → ℝ) l) (w328243 : w017403 ≤ w850611)
    (hQ : w912127 p N q d t σ B i (w546357 ρ) P ∈ w271546 p _ (w080701.w702044 p) (Fin.cases w579066 wn : Fin (N +
        1) → ℝ) w858269) :
    w954045 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i ρ a P ∈ w271546 p _ (w080701.w702044 p) ω (w858269 + (w850611 -
        w017403)) := by
  classical
  refine Submodule.sum_mem _ fun I hI => ?_
  have hlt := (Finset.mem_filter.1 hI).2
  have h1 := w136639 ω _ (w650828 p N q d t i ρ a)
    (w593328 N q d t hL i ρ a ω w579066 wn h0 hn) (w780248 I hQ)
  have hm : (monomial I 1 : v129527 (w080701.w702044 p) fun _ : Fin (N + 1) => w907265 N q t + 1) ∈
      w271546 p _ (w080701.w702044 p) (Fin.cases 0 (fun _ => w850611) : Fin (N + 1) → ℝ)
        (v957260 p (Fin.cases 0 (fun _ => w850611) : Fin (N + 1) → ℝ) I) :=
    w606670.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have h2 := w136639 ω _ (w650449 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i ρ a)
    (w498312 N q d t hL hR σ B w546357 M M₀ w403562 j₁ j₂ i ρ a ω w850611 w410079 hy
      (fun k b => (hn k b).trans_le (hu k)) (h0 ▸ he)) hm
  refine w688939 ?_ (w294710 h1 h2)
  have hI0 : 0 ≤ v957260 p 1 I := w073840 (fun _ => zero_le_one) I
  have hlo : w017403 * v957260 p 1 I ≤ v957260 p (Fin.cases w579066 wn : Fin (N + 1) → ℝ) I := by
    rw [← w913505 (fun _ => w017403) w017403 I (fun _ _ => rfl)]
    exact w946431 w159613 I
  have hhi : v957260 p (Fin.cases 0 (fun _ => w850611) : Fin (N + 1) → ℝ) I ≤ w850611 * v957260 p 1 I := by
    rw [← w913505 (fun _ => w850611) w850611 I (fun _ _ => rfl)]
    refine w946431 (fun l => ?_) I
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
    · simpa using hWr
    · simp
  nlinarith
end low

section term
variable (N q d t u : ℕ) {R : Type} [CommRing R]

variable (p) in
def w259959 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (P : v129527 (w080701.w702044 p) fun _ : Fin N => w907265
        N q t + 1) :
    w211469 p N q d t :=
  (∏ ρ ∈ Finset.univ.erase ρ₀, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
      (w080701.w702044 p)
      (X (w549288.f670928 ρ, i)) ^ cn ρ) *
    X (w593775 N q d t (w549288.f670928 ρ₀, i)) ^ (p ^ w907265 N q t * (cn ρ₀ - w391680 N q d t) - (w907265 N q t + 1) *
        W) *
    w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X (w549288.n'
            ρ₀, i)) ^ w391680 N q d t *
    w954045 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i ρ₀ a P

theorem w495725 {m T W cn : ℕ} {γ : ℝ} (hW : (W : ℝ) = γ * (p : ℝ) ^ m) (hT : T ≤ cn)
    (hle : (m + 1) * W ≤ p ^ m * (cn - T)) :
    ((p ^ m * (cn - T) - (m + 1) * W : ℕ) : ℝ) / (p : ℝ) ^ m = cn - T - (m + 1) * γ := by
  have hp : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hT, Nat.cast_mul, hW]
  push_cast
  field_simp

theorem w511705 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin
        N) (i ρ₀ : Fin d)
    (cn : Fin d → ℕ) (W : ℕ) (a : Fin (N - 1) → WittVector p (w080701.w702044 p))
    (P : v129527 (w080701.w702044 p) fun _ : Fin N => w907265 N q t + 1) (ω : w549288 N q d (w818331 N t) × Fin d → ℝ)
    (w579066 wn w865836 : ℝ) (h0 : ∀ ρ, ω (w549288.f670928 ρ, i) = w579066) (hn : ω (w549288.n' ρ₀, i) = wn)
    (w800715 : w954045 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i ρ₀ a P ∈ w271546 p _ (w080701.w702044 p) ω w865836)
    (hsum : ∑ ρ, cn ρ = w851471 N q d t * w391680 N q d t) :
    w259959 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i ρ₀ cn W a P ∈ w271546 p _ (w080701.w702044 p) ω
      (((w851471 N q d t * w391680 N q d t : ℕ) - cn ρ₀ : ℝ) * w579066 +
        ((p ^ w907265 N q t * (cn ρ₀ - w391680 N q d t) - (w907265 N q t + 1) * W : ℕ) : ℝ) * (w579066 / (p : ℝ) ^
            w907265 N q t) +
        w391680 N q d t * wn + w865836) := by
  have h1 := w195122 ω (Finset.univ.erase ρ₀)
    (fun ρ => w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
        (w549288.f670928 ρ, i)))
    cn (fun ρ => ω (w549288.f670928 ρ, i)) (fun ρ _ => w447312 (w907265 N q t) ω _)
  have h2 := w640214 (p := p) (K := w080701.w702044 p) (ι := w549288 N q d (w818331 N t) × Fin
      d) (w907265 N q t) ω (w549288.f670928 ρ₀, i)
    (p ^ w907265 N q t * (cn ρ₀ - w391680 N q d t) - (w907265 N q t + 1) * W)
  have h3 := w539713 (w447312 (p := p) (K := w080701.w702044 p) (ι := w549288 N q d (w818331 N
      t) × Fin d) (w907265 N q t) ω (w549288.n' ρ₀, i)) (w391680 N q d t)
  refine w688939 (le_of_eq ?_) (w294710 (w294710 (w294710 h1 h2) h3) w800715)
  have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) = ((w851471 N q d t * w391680 N q d t : ℕ) :
      ℝ) - cn ρ₀ := by
    have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
    rw [hsum] at this
    have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ = ((w851471 N q d t * w391680 N q d t :
        ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h' ⊢
    linarith
  simp only [h0, hn, ← Finset.sum_mul, hs]
  try push_cast
  try ring
end term

section w148815
variable (N q d t u : ℕ) {R : Type} [CommRing R]

omit [Fact p.Prime] in
theorem w399422 {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    w199037 p (fun _ : ι => m + 1) K (X l) = X (⟨(l, 0), Nat.succ_pos m⟩ : v973332 fun _ : ι => m +
            1) ^ p ^ m := by
  rw [w199037, aeval_X, w945139, Nat.add_sub_cancel]
  try rfl

theorem w481406 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix
    (Fin N) (Fin N) R)
    (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X (w549288.v034202,
            i)) -
            (∑ ρ, w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                (w549288.f670928 ρ, i))) ^
              w851471 N q d t * w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t +
                      1) (w080701.w702044 p) (X (w549288.w456816, i)) ∈
      w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
        (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1)) := by
  have h := w040499 N q d t u p R σ B w546357 M M₀ w403562 j₁ j₂ (.inr (.inr (.inl
      0))) i (w095145 N q d t u)
  simpa [w313563, w693312, map_sub, map_mul, map_pow, map_sum, rename_X, map_X] using h

theorem w043409 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q →
    Matrix (Fin N) (Fin N) R)
    (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) :
    w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X (w549288.n' ρ,
            i)) -
            w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                    (w549288.f670928 ρ, i)) *
              w199037 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (X
                      (w549288.w456816, i)) ∈
      w783971 p (w080701.w702044 p) (w907265 N q t + 1) (w898457 N q d t u)
        (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1)) := by
  have h := w040499 N q d t u p R σ B w546357 M M₀ w403562 j₁ j₂ (.inr (.inl
      ρ)) i (w095145 N q d t u)
  simpa [w313563, w693312, map_sub, map_mul, rename_X, map_X] using h
end w148815

end w403962.w560503
