import P.M44696
import P.M47639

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
  set E : ℤ := Finsupp.weight (fun w : v973332 fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 * (2 * w.1.2)) I'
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
