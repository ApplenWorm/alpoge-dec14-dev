import P.M19414
import P.M24978

noncomputable section
namespace w439130.w078010.w549697
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

section w057328
variable {K S μ : Type} [Field K] [CommRing S] [Algebra K S]

def w866402 (L : ℤ) (n : ℤ) (U : ℕ) : Submodule K S :=
  if L * U ≤ n then ⊤ else ⊥

private theorem w024321 {p m : ℕ} {Ψ : ℤ → ℕ → Submodule K S} {n : ℤ}
    {f : v129527 S fun _ : μ => m + 1} :
    f ∈ w739323 p m Ψ n ↔
      ∀ d, f.coeff d ∈ Ψ n (Finsupp.weight (fun v : v973332 fun _ : μ => m + 1 => p ^ v.1.2) d) :=
  Iff.rfl

theorem w785480 (p m : ℕ) (L : ℤ) :
    w362898 (w739323 (μ := μ) p m (w866402 (K := K) (S := S) L)) := by
  refine w469935 (fun U a b hab => ?_) ?_ (fun a b U U' => ?_)
  · unfold w866402
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hab) h2
    · exact bot_le
    · exact le_rfl
  · simp [w866402]
  · unfold w866402
    split_ifs with h1 h2 h3 <;> simp_all
    push_cast
    linarith

theorem w890533 {p m : ℕ} {L n : ℤ} (hn : 0 ≤ n) (s : S) :
    (C s : v129527 S fun _ : μ => m + 1) ∈ w739323 p m (w866402 (K := K) L) n := by
  classical
  rw [w024321]
  intro d
  rw [coeff_C]
  split_ifs with h
  · subst h
    simp [w866402, hn]
  · exact zero_mem _

theorem w300543 {p m : ℕ} {L n : ℤ} (v : v973332 fun _ : μ => m + 1)
    (hn : L * p ^ v.1.2 ≤ n) :
    (X v : v129527 S fun _ : μ => m + 1) ∈ w739323 p m (w866402 (K := K) L) n := by
  classical
  rw [w024321]
  intro d
  rw [coeff_X']
  split_ifs with h
  · subst h
    simp [w866402, Finsupp.weight_single, hn]
  · exact zero_mem _
end w057328

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

def w815980 (A : Finset κ) (L : ℤ) (v : v973332 fun _ : κ => m + 1) : ℤ :=
  if v.1.1 ∈ A then L * p ^ v.1.2 else 0

theorem w491085 (A : Finset κ) (L : ℤ) (I : v174850 fun _ : κ => m + 1) :
    Finsupp.weight (w815980 (p := p) A L) I = L * ∑ a ∈ A, (w731930 p I a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, w731930, Nat.cast_sum, Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [w815980, Nat.cast_mul, Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, mul_ite,
    mul_zero]
  rw [Finset.sum_ite_eq, nsmul_eq_mul]
  split_ifs <;> ring

theorem w815908 {R : Type} [CommRing R] {L : ℤ} {A : Finset κ}
    (f : R →+* w411010 m S ν κ A) (hf : ∀ r, ∃ s : S, f r = C (C s)) (y : WittVector p R) :
    w265480 p m (w739323 (μ := ν × A) p m (w866402 (K := K) L)) (w815980 (p := p) A L) 0
      (WittVector.map f y) := by
  classical
  intro j _ I
  rw [WittVector.map_coeff]
  obtain ⟨s, hs⟩ := hf (y.coeff j)
  rw [hs, coeff_C]
  split_ifs with h
  · subst h
    refine w890533 ?_ s
    simp only [map_zero, zero_sub]
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    linarith
  · exact zero_mem _

theorem w404212 (hSub : v697191) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : w300491 p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) {L : ℤ}
    (hL : 0 ≤ L) (l : σ ⊕ ν) :
    w265480 p m (w739323 (μ := ν × A) p m (w866402 (K := K) L)) (w815980 (p := p) A L) 0
      (w865698 ρ x v A l) := by
  have hΦ := w785480 (K := K) (S := S) (μ := ν × A) p m L
  have w483280 : ∀ {a b : WittVector p (w411010 m S ν κ A)},
      w265480 p m (w739323 (μ := ν × A) p m (w866402 (K := K) L)) (w815980 (p := p) A L) 0 a →
      w265480 p m (w739323 (μ := ν × A) p m (w866402 (K := K) L)) (w815980 (p := p) A L) 0 b →
      w265480 p m (w739323 (μ := ν × A) p m (w866402 (K := K) L)) (w815980 (p := p) A L) 0
        (a * b) := fun ha hb => by
    have := w265480.mul hSub hΦ ha hb
    rwa [zero_add] at this
  have hK : ∀ b : WittVector p K, w265480 p m (w739323 (μ := ν × A) p m (w866402 (K := K) L))
      (w815980 (p := p) A L) 0 (WittVector.map (algebraMap K (w411010 m S ν κ A)) b) :=
    w815908 _ fun r => ⟨algebraMap K S r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hS : ∀ s : WittVector p S, w265480 p m (w739323 (μ := ν × A) p m (w866402 (K := K) L))
      (w815980 (p := p) A L) 0 (WittVector.map (algebraMap S (w411010 m S ν κ A)) s) :=
    w815908 _ fun r => ⟨r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hu : ∀ a : κ, w265480 p m (w739323 (μ := ν × A) p m (w866402 (K := K) L))
      (w815980 (p := p) A L) 0 (w317477 p (fun _ : κ => m + 1) (v129527 S fun _ : ν × A => m + 1) a) :=
    fun a => w265480.w317477 hΦ a fun j hj => by
      have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j * L := by positivity
      simp only [w815980]
      split_ifs <;> nlinarith
  have hfr : ∀ l, w265480 p m (w739323 (μ := ν × A) p m (w866402 (K := K) L))
      (w815980 (p := p) A L) 0 (w969777 (m := m) v A l) := fun l =>
    w265480.v078602 hSub hΦ _ _ fun a _ => w483280 (hS _) (hu a)
  have w000881 : ∀ z : σ ⊕ ν → WittVector p (w411010 m S ν κ A),
      (∀ l, w265480 p m (w739323 (μ := ν × A) p m (w866402 (K := K) L)) (w815980 (p := p) A L) 0
        (z l)) → ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K),
      w265480 p m (w739323 (μ := ν × A) p m (w866402 (K := K) L)) (w815980 (p := p) A L) 0
        (eval₂ (WittVector.map (algebraMap K (w411010 m S ν κ A))) z F) :=
    fun z hz F => w265480.eval hSub hΦ _ z hK hz F
  have hx : ∀ l, w265480 p m (w739323 (μ := ν × A) p m (w866402 (K := K) L))
      (w815980 (p := p) A L) 0 (WittVector.map (algebraMap S (w411010 m S ν κ A)) (x l)) :=
    fun l => hS _
  cases l with
  | inl s => exact hfr _
  | inr i =>
    have hT : ∀ a : A, w265480 p m (w739323 (μ := ν × A) p m (w866402 (K := K) L))
        (w815980 (p := p) A L) (-L)
        (WittVector.map C (w822976 (m := m) ρ x v A (i, a))) := fun a =>
      w265480.v629719 _ fun j hj => by
        simp only [w822976, WittVector.coeff_mk, dif_pos (show j < m + 1 by omega)]
        refine w300543 _ ?_
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        nlinarith
    have w598513 : ∀ a : A, w265480 p m (w739323 (μ := ν × A) p m (w866402 (K := K) L))
        (w815980 (p := p) A L) L
        (w317477 p (fun _ : κ => m + 1) (v129527 S fun _ : ν × A => m + 1) a) := fun a =>
      w265480.w317477 hΦ (a : κ) fun j hj => by
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        simp only [w815980, if_pos a.2]
        nlinarith
    show w265480 _ _ _ _ _ (_ + _ + _)
    refine (w265480.add hSub hΦ (w265480.add hSub hΦ ?_ ?_).1 ?_).1
    · exact w265480.v121055 hSub hΦ (w265480.v121055 hSub hΦ (w000881 _ (fun l => (w265480.add hSub hΦ (hx l) (hfr l)).1) _)
        (w000881 _ hx _)) (w265480.v078602 hSub hΦ _ _ fun l _ => w483280 (w000881 _ hx _) (hfr l))
    · exact w265480.v078602 hSub hΦ _ _ fun a _ =>
        w483280 (w265480.v078602 hSub hΦ _ _ fun l _ => w483280 (w000881 _ hx _) (hS _)) (hu a)
    · refine w265480.v078602 hSub hΦ _ _ fun a _ => ?_
      have := w265480.mul hSub hΦ (hT a) (w598513 a)
      rwa [neg_add_cancel] at this

theorem w400680 (hSub : v697191)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : v174850 fun _ : σ ⊕ ν => m + 1)
    (I : v174850 fun _ : κ => m + 1) (d : v174850 fun _ : ν × A => m + 1)
    (h : ((ev (v129527 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (w865698 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    Finsupp.weight (fun q : v973332 fun _ : ν × A => m + 1 => p ^ q.1.2) d ≤ ∑ a ∈ A, w731930 p I a := by
  set E : ℤ := Finsupp.weight (fun w : v973332 fun _ : σ ⊕ ν => m + 1 =>
      (p : ℤ) ^ w.1.2 * (2 * w.1.2)) I'
    with hE
  have w076856 : 0 ≤ E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have w745764 : Finsupp.weight (fun w : v973332 fun _ : σ ⊕ ν => m + 1 =>
      (p : ℤ) ^ w.1.2 * ((fun _ => (0 : ℤ)) w.1.1 - 2 * w.1.2)) I' = -E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hΦ := w785480 (K := K) (S := S) (μ := ν × A) p m (E + 1)
  have hmem := w265480.v466343 hSub hΦ (fun _ => (0 : ℤ)) (w865698 ρ x v A)
    (w404212 hSub ρ x v A (by linarith)) I' I
  rw [w024321] at hmem
  have hd := hmem d
  rw [w745764, w491085] at hd
  unfold w866402 at hd
  split_ifs at hd with hc
  · have hT : (0 : ℤ) ≤ ∑ a ∈ A, (w731930 p I a : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
    have key : ((Finsupp.weight (fun q : v973332 fun _ : ν × A => m + 1 => p ^ q.1.2) d  : ℕ) : ℤ) ≤
        ∑ a ∈ A, (w731930 p I a : ℤ) := by
      by_contra hlt
      push_neg at hlt
      have h1 : ∑ a ∈ A, (w731930 p I a : ℤ) + 1 ≤
          ((Finsupp.weight (fun q : v973332 fun _ : ν × A => m + 1 => p ^ q.1.2) d : ℕ) : ℤ) := by
        omega
      nlinarith
    exact_mod_cast key
  · exact absurd (by simpa using hd) h
end Frame

end w439130.w078010.w549697

end

noncomputable section
namespace w439130.w078010.w549697
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

private theorem w585398 {ι R : Type} [CommRing R] (i : ι) (f : MvPolynomial ι R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  classical
  refine Finset.sup_le fun a ha => ?_
  rw [mem_support_iff, coeff_pderiv] at ha
  have h1 : a + Finsupp.single i 1 ∈ f.support := mem_support_iff.2 (left_ne_zero_of_mul ha)
  refine le_trans ?_ (le_totalDegree h1)
  show a.degree ≤ (a + Finsupp.single i 1).degree
  rw [map_add]; exact Nat.le_add_right _ _

section Span
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K] {S η μ : Type} [CommRing S] [Algebra K S]

def w565369 (w : η → WittVector p S) (c : ℕ) : ℤ → Submodule K (v129527 S fun _ : μ => m + 1) :=
  w739323 p m fun n _ => w714333 p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m)

variable {p m K}

theorem w237226 {w : η → WittVector p S} {c : ℕ} {n : ℤ} {f : v129527 S fun _ : μ => m + 1} :
    f ∈ w565369 p m K w c n ↔ ∀ d, f.coeff d ∈ w714333 p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m) :=
  Iff.rfl

theorem w597953 [CharP K p] (w862524 : v748001.w800262) (w : η → WittVector p S) (c : ℕ) :
    w362898 (w565369 p m K (μ := μ) w c) := by
  obtain ⟨hmono, h1, hmul, -⟩ := w862524 p K (m + 1) η S w
  refine w469935 (fun U a b hab => hmono ?_) ?_ (fun a b U U' => ?_)
  · have : (a : ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  · simpa using h1
  · rw [Submodule.mul_le]
    intro y hy z hz
    have := hmul _ _ y z hy hz
    convert this using 2
    push_cast
    ring

theorem w067526 {w : η → WittVector p S} {c : ℕ} {n : ℤ} {s : S}
    (hs : s ∈ w714333 p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m)) :
    (C s : v129527 S fun _ : μ => m + 1) ∈ w565369 p m K w c n := by
  classical
  rw [w237226]
  intro d
  rw [coeff_C]
  split_ifs
  · exact hs
  · exact zero_mem _

theorem w393577 [CharP K p] (w862524 : v748001.w800262) {w : η → WittVector p S} {c : ℕ} {n : ℤ}
    (hn : 0 ≤ n) (v : v973332 fun _ : μ => m + 1) :
        (X v : v129527 S fun _ : μ => m + 1) ∈ w565369 p m K w c n := by
  classical
  obtain ⟨hmono, h1, -⟩ := w862524 p K (m + 1) η S w
  rw [w237226]
  intro d
  rw [coeff_X']
  split_ifs
  · refine hmono ?_ h1
    have : (0 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  · exact zero_mem _
end Span

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ] {η : Type}

theorem w925405 (w : η → WittVector p S) (c : ℕ) (A : Finset κ) {R : Type} [CommRing R]
    (f : R →+* w411010 m S ν κ A) (g : R → S) (hf : ∀ r, f r = C (C (g r))) {γ : ℤ}
    (y : WittVector p R) (hy : ∀ j ≤ m, g (y.coeff j) ∈
      w714333 p K (m + 1) w ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - γ)) / (p : ℝ) ^ m)) :
    w265480 p m (w565369 p m K (μ := ν × A) w c) 0 γ (WittVector.map f y) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, hf, coeff_C]
  split_ifs with h
  · subst h
    refine w067526 ?_
    convert hy j hj using 3
    simp only [map_zero, zero_sub]
    push_cast
    ring
  · exact zero_mem _

theorem w365655 (w862524 : v748001.w800262) {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (ha : w130144 p K (m + 1) w c a) {j : ℕ} (hj : j ≤ m) :
    a.coeff j ∈ w714333 p K (m + 1) w
      ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - ((-1 : ℤ) : ℝ))) / (p : ℝ) ^ m) := by
  obtain ⟨hmono, -⟩ := w862524 p K (m + 1) η S w
  refine hmono ?_ (ha j (Nat.lt_succ_of_le hj))
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  calc (c : ℝ) * (p : ℝ) ^ (j + 1) * (p : ℝ) ^ m = c * p ^ j * p ^ m * p * 1 := by ring
    _ ≤ c * p ^ j * p ^ m * p * (2 * j + 1) := by gcongr; linarith
    _ = c * (p ^ j * (2 * j - ((-1 : ℤ) : ℝ))) * p ^ (m + 1) := by push_cast; ring

theorem w890910 (w862524 : v748001.w800262) (hSub : v697191) {η : Type}
    (w : η → WittVector p S) {c k : ℕ}
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : v174850 fun _ : σ ⊕ ν => m + 1)
    (I : v174850 fun _ : κ => m + 1) (d : v174850 fun _ : ν × A => m + 1)
    (hk : m + 2 ≤ k) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hx : ∀ l, w130144 p K (m + 1) w c (x l) ∧ ∀ a, w130144 p K (m + 1) w c (v l a))
    (hI : Finsupp.weight (fun q : v973332 fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' ≤ k * p ^ m) :
    ((ev (v129527 S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (w865698 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ∈ w714333 p K (m + 1) w ((c + k + 2) ^ 4 : ℕ) := by
  classical
  have hΦ : w362898 (w565369 p m K (μ := ν × A) w c) := w597953 w862524 w c
  obtain ⟨hmono, h1, -⟩ := w862524 p K (m + 1) η S w
  have w584220 : ∀ {γ γ' δ : ℤ} {a b : WittVector p (w411010 m S ν κ A)}, δ ≤ γ + γ' →
      w265480 p m (w565369 p m K (μ := ν × A) w c) 0 γ a →
      w265480 p m (w565369 p m K (μ := ν × A) w c) 0 γ' b →
      w265480 p m (w565369 p m K (μ := ν × A) w c) 0 δ (a * b) :=
    fun h ha hb => w265480.mono hΦ h (w265480.mul hSub hΦ ha hb)
  have hK : ∀ b : WittVector p K, w265480 p m (w565369 p m K (μ := ν × A) w c) 0 0
      (WittVector.map (algebraMap K (w411010 m S ν κ A)) b) := fun b =>
    w925405 w c A _ (algebraMap K S) (fun r => by simp [MvPolynomial.algebraMap_apply]) b
      fun j _ => by
        refine hmono ?_ (by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ h1)
        simp only [Int.cast_zero, sub_zero]
        positivity
  have hS : ∀ s : WittVector p S, (∀ j ≤ m, s.coeff j ∈ w714333 p K (m + 1) w
      ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - ((-1 : ℤ) : ℝ))) / (p : ℝ) ^ m)) →
      w265480 p m (w565369 p m K (μ := ν × A) w c) 0 (-1)
        (WittVector.map (algebraMap S (w411010 m S ν κ A)) s) := fun s hs =>
    w925405 w c A _ id (fun r => by simp [MvPolynomial.algebraMap_apply]) s hs
  have hX : ∀ l, w265480 p m (w565369 p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (w411010 m S ν κ A)) (x l)) := fun l =>
    hS _ fun j hj => w365655 w862524 (hx l).1 hj
  have hV : ∀ l a, w265480 p m (w565369 p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (w411010 m S ν κ A)) (v l a)) := fun l a =>
    hS _ fun j hj => w365655 w862524 ((hx l).2 a) hj
  have hu : ∀ a : κ, w265480 p m (w565369 p m K (μ := ν × A) w c) 0 0
      (w317477 p (fun _ : κ => m + 1) (v129527 S fun _ : ν × A => m + 1) a) := fun a =>
    w265480.w317477 hΦ a fun j _ => by
      change (p : ℤ) ^ j * ((0 : ℤ) - 2 * j) ≤ 0
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * j := by positivity
      nlinarith
  have hT : ∀ q, w265480 p m (w565369 p m K (μ := ν × A) w c) 0 0
      (WittVector.map C (w822976 (m := m) ρ x v A q)) := fun q =>
    w265480.v629719 (κ := κ) (ω := 0) _ fun j hj => by
      rw [w822976, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj)]
      refine w393577 w862524 ?_ _
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * j := by positivity
      nlinarith
  have hfr : ∀ l, w265480 p m (w565369 p m K (μ := ν × A) w c) 0 (-1) (w969777 (m := m) v A l) :=
    fun l => w265480.v078602 hSub hΦ _ _ fun a _ => w584220 (by norm_num) (hV l a) (hu a)
  have hE : ∀ z : σ ⊕ ν → WittVector p (w411010 m S ν κ A),
      (∀ l, w265480 p m (w565369 p m K (μ := ν × A) w c) 0 (-1) (z l)) →
      ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K), F.totalDegree ≤ k →
      w265480 p m (w565369 p m K (μ := ν × A) w c) 0 (-(k : ℤ))
        (eval₂ (WittVector.map (algebraMap K (w411010 m S ν κ A))) z F) :=
    fun z hz F hF => w265480.w373429 hSub hΦ _ z hK hz F hF
  have hsum : ∀ l, w265480 p m (w565369 p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (w411010 m S ν κ A)) (x l) + w969777 (m := m) v A l) :=
    fun l => (w265480.add hSub hΦ (hX l) (hfr l)).1
  have w167635 : ∀ l, w265480 p m (w565369 p m K (μ := ν × A) w c) 0 (-((k : ℤ) + 1))
      (w865698 ρ x v A l) := by
    intro l
    cases l with
    | inl s =>
      simp only [w865698, Sum.elim_inl]
      exact w265480.mono hΦ (by linarith) (hfr (.inl s))
    | inr i =>
      simp only [w865698, Sum.elim_inr]
      refine (w265480.add hSub hΦ (w265480.add hSub hΦ (w265480.v121055 hSub hΦ (w265480.v121055 hSub hΦ ?_ ?_) ?_) ?_).1 ?_).1
      · exact w265480.mono hΦ (by linarith) (hE _ hsum _ (hρ i))
      · exact w265480.mono hΦ (by linarith) (hE _ hX _ (hρ i))
      · exact w265480.v078602 hSub hΦ _ _ fun l _ =>
          w584220 (by linarith) (hE _ hX _ ((w585398 _ _).trans (hρ i))) (hfr l)
      · exact w265480.v078602 hSub hΦ _ _ fun a _ => w584220 (δ := -((k : ℤ) + 1)) (by linarith)
          (w265480.v078602 hSub hΦ _ _ fun l _ => w584220 (δ := -((k : ℤ) + 1)) (by linarith)
            (hE _ hX _ ((w585398 _ _).trans (hρ i))) (hV l a)) (hu a)
      · exact w265480.v078602 hSub hΦ _ _ fun a _ => w584220 (by linarith) (hT _) (hu a)
  have w295639 := w265480.v466343 hSub hΦ (fun _ => -((k : ℤ) + 1)) (w865698 ρ x v A) w167635 I' I
  rw [w237226] at w295639
  refine hmono ?_ (w295639 d)
  beta_reduce
  have h0 : Finsupp.weight (0 : (v973332 fun _ : κ => m + 1) → ℤ) I = 0 := by
    simp [Finsupp.weight_apply]
  have hN : -Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I' ≤
      ((k : ℤ) + 1 + 2 * m) *
        ((Finsupp.weight (fun q : v973332 fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' : ℕ) : ℤ) := by
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, smul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have hq : (q.1.2 : ℤ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ q.2
    have hIP : (0 : ℤ) ≤ (I' q : ℤ) * (p : ℤ) ^ q.1.2 := by positivity
    nlinarith [mul_nonneg hIP (sub_nonneg.mpr hq)]
  have hW : ((Finsupp.weight (fun q : v973332 fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' : ℕ) : ℤ) ≤
      k * p ^ m := by exact_mod_cast hI
  have w724196 : c * (k + 1 + 2 * m) * k ≤ (c + k + 2) ^ 4 := by
    have e1 : c * (k + 1 + 2 * m) * k ≤ (c + k + 2) * (3 * (c + k + 2)) * (c + k + 2) := by
      gcongr <;> omega
    have h3 : 3 ≤ c + k + 2 := by omega
    calc c * (k + 1 + 2 * m) * k ≤ (c + k + 2) * (3 * (c + k + 2)) * (c + k + 2) := e1
      _ = 3 * ((c + k + 2) * (c + k + 2) * (c + k + 2)) := by ring
      _ ≤ (c + k + 2) * ((c + k + 2) * (c + k + 2) * (c + k + 2)) := Nat.mul_le_mul_right _ h3
      _ = (c + k + 2) ^ 4 := by ring
  have w512847 : (c : ℤ) * (Finsupp.weight (0 : (v973332 fun _ : κ => m + 1) → ℤ) I -
      Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I') ≤
      (((c + k + 2) ^ 4 : ℕ) : ℤ) * (p : ℤ) ^ m := by
    rw [h0, zero_sub]
    have hc : (0 : ℤ) ≤ c := by positivity
    have w532320 : (0 : ℤ) ≤ (k : ℤ) + 1 + 2 * m := by positivity
    have w304452 : (c : ℤ) * (k + 1 + 2 * m) * k ≤ (((c + k + 2) ^ 4 : ℕ) : ℤ) := by
      exact_mod_cast w724196
    have w527694 : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
    calc (c : ℤ) * -Finsupp.weight (fun v : v973332 fun _ : σ ⊕ ν => m + 1 =>
          (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I'
        ≤ c * (((k : ℤ) + 1 + 2 * m) * (k * p ^ m)) :=
          mul_le_mul_of_nonneg_left (hN.trans (mul_le_mul_of_nonneg_left hW w532320)) hc
      _ = (c * (k + 1 + 2 * m) * k) * p ^ m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right w304452 w527694
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  rw [div_le_iff₀ hp]
  have := (Int.cast_le (R := ℝ)).mpr w512847
  push_cast at this ⊢
  linarith

end Frame

end w439130.w078010.w549697

end
