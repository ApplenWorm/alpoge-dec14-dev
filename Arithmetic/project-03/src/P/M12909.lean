module
public import P.M34581
public import P.M23946
public import P.M81379
public import P.M27869

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w798481
open w313156 NumberField Height MvPolynomial Module w439130.V.w618655 w439130.V.v878938 System
open Fintype (card)

namespace w335817

variable {S : System} (lead : S.B → S.σ)

def v710062 : S.v810589 lead ⊕ S.ν → S.σ ⊕ S.ν := Sum.map Subtype.val id

def w754557 : S.σ ⊕ S.ν → MvPolynomial (S.v810589 lead ⊕ S.ν) ℤ
  | .inl s => if h : lead (S.β (.inl s)) ≠ s then X (.inl ⟨s, h⟩) else 1
  | .inr j => X (.inr j)

theorem w116041 (m : S.v810589 lead ⊕ S.ν) (o : S.σ ⊕ S.ν) :
    pderiv m (w754557 lead o) = if o = v710062 lead m then 1 else 0 := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp only [w754557, dite_eq_left_of_eq_true (eq_true h), pderiv_X, Pi.single_apply]
      rcases m with t | j <;> simp [v710062, eq_comm, Subtype.ext_iff]
    · simp only [w754557, dite_eq_right_of_eq_false (eq_false h), pderiv_one]
      rcases m with t | j
      · have : s ≠ t.1 := fun e => t.2 (e ▸ not_not.mp h)
        simp [v710062, this]
      · simp [v710062]
  · simp only [w754557, pderiv_X, Pi.single_apply]
    rcases m with t | j' <;> simp [v710062, eq_comm]

variable {lead}

theorem w250685 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.w192684 lead x) (o : S.σ ⊕ S.ν) :
    aeval (x ∘ v710062 lead) (w754557 lead o) = x o := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp [w754557, h, v710062]
    · have h1 := hn.2 s
      rw [not_not.mp h] at h1
      simp [w754557, h, h1]
  · simp [w754557, v710062]

theorem w275130 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.w192684 lead x)
    (P : MvPolynomial (S.σ ⊕ S.ν) ℤ) : aeval (x ∘ v710062 lead) (aeval (w754557 lead) P) = aeval x P := by
  rw [← AlgHom.comp_apply, comp_aeval]
  rw [show (fun o => aeval (x ∘ v710062 lead) (w754557 lead o)) = x from funext (w250685 hn)]

theorem w755543 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.w192684 lead x)
    (P : MvPolynomial (S.σ ⊕ S.ν) ℤ) (m : S.v810589 lead ⊕ S.ν) :
    aeval (x ∘ v710062 lead) (pderiv m (aeval (w754557 lead) P)) = aeval x (pderiv (v710062 lead m) P) := by
  have h : pderiv m (aeval (w754557 lead) P) =
      ∑ o, aeval (w754557 lead) (pderiv o P) * pderiv m (w754557 lead o) := by
    convert w439130.w966260.w930355.w509024 _ _ (pderiv m) (w754557 lead) P <;> congr
  rw [h]
  simp only [w116041, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (v710062 lead m)]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact w275130 hn _

theorem w618209 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.v724991 x v)
    (s : S.v810589 lead) {t : S.σ} (ht : lead (S.β (.inl t)) = t) : v s.1 (.inl t) = 0 := by
  rw [hyp.2.2.1 s.1 t, ite_eq_right_iff]
  rintro rfl
  exact absurd ht s.2

variable (lead) in
theorem w129384 {M : Type} [AddCommMonoid M] (f : S.σ ⊕ S.ν → M)
    (hf : ∀ t, lead (S.β (.inl t)) = t → f (.inl t) = 0) : ∑ m, f (v710062 lead m) = ∑ o, f o := by
  simp only [Fintype.sum_sum_type, v710062, Sum.map_inl, Sum.map_inr, id]
  congr 1
  have h := Fintype.sum_subtype_add_sum_subtype (fun t => lead (S.β (.inl t)) ≠ t) (fun t => f (.inl t))
  rw [Finset.sum_eq_zero (s := Finset.univ)
    (fun (t : {t // ¬lead (S.β (.inl t)) ≠ t}) _ => hf t.1 (not_not.mp t.2)), add_zero] at h
  exact h

theorem w817923 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.v724991 x v)
    (s : S.v810589 lead) (o : S.σ ⊕ S.ν) :
    ∑ m, v s.1 (v710062 lead m) * aeval (x ∘ v710062 lead) (pderiv m (w754557 lead o)) = v s.1 o := by
  simp only [w116041, apply_ite (aeval _), map_one, map_zero, mul_ite, mul_one, mul_zero]
  rw [w129384 lead (fun o' => if o = o' then v s.1 o' else 0) fun t ht => by
    split_ifs <;> simp [w618209 hyp s ht]]
  simp

variable (lead) in
def w297194 (i : S.ν) : MvPolynomial (S.v810589 lead ⊕ S.ν) ℤ := aeval (w754557 lead) (S.ρ i)

theorem w476602 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.v724991 x v)
    (hn : S.w192684 lead x) :
    v732650 (w297194 lead) (x ∘ v710062 lead) fun s m => v s.1 (v710062 lead m) := by
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [w297194, w275130 hn]
    exact hyp.1 i
  · have h : (Matrix.of fun i j => aeval (x ∘ v710062 lead) (pderiv (.inr j) (w297194 lead i))) =
        Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i)) := by
      ext i j
      simp only [Matrix.of_apply, w297194, w755543 hn]
      rfl
    rw [h]
    exact hyp.2.1
  · simp only [v710062, Sum.map_inl]
    rw [hyp.2.2.1]
    simp [Subtype.ext_iff]
  · simp only [w297194, w755543 hn]
    rw [w129384 lead (fun o => v s.1 o * aeval x (pderiv o (S.ρ i))) fun t ht => by
      simp [w618209 hyp s ht]]
    exact hyp.2.2.2 s.1 i

variable (S) in
abbrev v696134 : Type := (S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3

def w427344 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : v696134 S) : F :=
  x k.1 / x k.2.1 + ((k.2.2 : ℕ) : F)

variable (lead) in
open Classical in
def w015405 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : v696134 S) : MvPolynomial (S.v810589 lead ⊕ S.ν) ℤ :=
  if x k.2.1 = 0 then C ((k.2.2 : ℕ) : ℤ) else w754557 lead k.1 + C ((k.2.2 : ℕ) : ℤ) * w754557 lead k.2.1

variable (lead) in
open Classical in
def w019561 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : v696134 S) : MvPolynomial (S.v810589 lead ⊕ S.ν) ℤ :=
  if x k.2.1 = 0 then 1 else w754557 lead k.2.1

def w223802 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (s : S.v810589 lead)
    (k : v696134 S) : F :=
  (v s.1 k.1 * x k.2.1 - x k.1 * v s.1 k.2.1) / x k.2.1 ^ 2

theorem w548734 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.w192684 lead x) (k : v696134 S) :
    aeval (x ∘ v710062 lead) (w019561 lead x k) ≠ 0 ∧
      aeval (x ∘ v710062 lead) (w019561 lead x k) * w427344 x k = aeval (x ∘ v710062 lead) (w015405 lead x k) := by
  by_cases h : x k.2.1 = 0
  · simp [w019561, w015405, w427344, h]
  · simp only [w019561, w015405, w427344, h, ↓reduceIte, map_add, map_mul, aeval_C, w250685 hn]
    refine ⟨h, ?_⟩
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
    field_simp

theorem w943876 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.v724991 x v)
    (hn : S.w192684 lead x) (s : S.v810589 lead) (k : v696134 S) :
    aeval (x ∘ v710062 lead) (w019561 lead x k) * w223802 x v s k =
      ∑ m, v s.1 (v710062 lead m) * (aeval (x ∘ v710062 lead) (pderiv m (w015405 lead x k)) -
        aeval (x ∘ v710062 lead) (pderiv m (w019561 lead x k)) * w427344 x k) := by
  by_cases h : x k.2.1 = 0
  · simp [w019561, w015405, w223802, h]
  · have hA := w817923 hyp s k.1
    have hB := w817923 hyp s k.2.1
    simp only [w019561, w015405, h, ↓reduceIte, map_add, Derivation.leibniz, pderiv_C, smul_eq_mul, map_mul, aeval_C, w250685 hn]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have e2 : ∑ m, v s.1 (v710062 lead m) * (((k.2.2 : ℕ) : F) *
        aeval (x ∘ v710062 lead) (pderiv m (w754557 lead k.2.1))) = ((k.2.2 : ℕ) : F) * v s.1 k.2.1 := by
      rw [← hB, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have w694113 : ∑ m, v s.1 (v710062 lead m) * (aeval (x ∘ v710062 lead) (pderiv m (w754557 lead k.2.1)) *
        w427344 x k) = v s.1 k.2.1 * w427344 x k := by
      rw [← hB, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hA, e2, w694113]
    simp only [w223802, w427344]
    field_simp
    ring

variable (lead) in
def w764696 (k : S.Frame) (t : S.v810589 lead) : v696134 S := (k.2.1 t, k.1 (S.β (.inl t.1)), k.2.2 t)

theorem w868765 : Function.Injective (v710062 lead) :=
  Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩

theorem w586498 {ι : Type} {a b : ℕ} {P : MvPolynomial ι ℤ} (h : v992012 a P) (hab : a ≤ b) :
    v992012 b P :=
  (w439130.w966260.w930355.w848758 ι 2 a b P 0 le_rfl).1 h hab

theorem w191211 {ι : Type} {c : ℤ} (hc : c.natAbs ≤ 2) : v992012 1 (C c : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_C c).trans_le (Nat.zero_le 1), ?_⟩
  change w439130.w966260.w930355.w526300 (monomial 0 c) ≤ 2 ^ 1
  rw [w439130.w966260.w930355.w289370]
  omega

theorem w721313 {ι : Type} (i : ι) : v992012 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨by simp, ?_⟩
  change w439130.w966260.w930355.w526300 (monomial _ 1) ≤ 2 ^ 1
  rw [w439130.w966260.w930355.w289370]
  omega

variable (lead) in
theorem w195569 (o : S.σ ⊕ S.ν) : v992012 1 (w754557 lead o) := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp only [w754557, dite_eq_left_of_eq_true (eq_true h)]
      exact w721313 _
    · simp only [w754557, dite_eq_right_of_eq_false (eq_false h)]
      exact w191211 (c := 1) (by norm_num)
  · exact w721313 _

theorem w010845 {ι B : Type} [Fintype ι] [DecidableEq B] {β : ι → B} {n : ℕ} {P : MvPolynomial ι ℤ}
    (hP : w313156.v721114 β n P) (hι : card ι ≤ n) : v992012 ((n + 1) ^ 2) P := by
  classical
  refine ⟨hP.2.1.trans (by nlinarith), ?_⟩
  have hle : ∀ m ∈ P.support, ∀ i, m i ≤ n := fun m hm i =>
    (w439130.w966260.w930355.w673611 m i).trans ((le_totalDegree hm).trans hP.2.1)
  have hcard : P.support.card ≤ (n + 1) ^ n := by
    calc P.support.card ≤ (Finset.univ : Finset (ι → Fin (n + 1))).card := by
          refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) n, by omega⟩) ?_ ?_
          · intro a _
            exact Finset.mem_univ _
          · intro a ha b hb hab
            ext i
            have h := congrFun hab i
            simp only [Fin.mk.injEq] at h
            rwa [min_eq_left (hle a ha i), min_eq_left (hle b hb i)] at h
      _ = (n + 1) ^ card ι := by simp
      _ ≤ (n + 1) ^ n := Nat.pow_le_pow_right (by omega) hι
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ _a ∈ P.support, n := Finset.sum_le_sum fun a _ => hP.2.2 a
    _ = P.support.card * n := by simp
    _ ≤ (n + 1) ^ n * (n + 1) := Nat.mul_le_mul hcard (by omega)
    _ = (n + 1) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ (2 ^ (n + 1)) ^ (n + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((n + 1) ^ 2) := by rw [← pow_mul, sq]

theorem w121863 {F : Type} [Field F] [NumberField F] (euler : w449102) (hl : S.w892719 lead)
    {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.v724991 x v) (hn : S.w192684 lead x)
    (o : S.σ ⊕ S.ν) : logHeight₁ (x o) ≤ ∑ b, w485692 S.β x b := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  refine w078653 (S.σ ⊕ S.ν) S.B F S.β x 1 ![1, x o] rfl ?_ ?_
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr ⟨o, rfl⟩
  · intro l hxl
    by_cases hs : ∃ s, S.β (.inl s) = S.β l
    · obtain ⟨s, hs⟩ := hs
      exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
    · push Not at hs
      exact absurd (euler S F x v hyp l hs) hxl

theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem w205599 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + b ≤ G b ∧ b * b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

theorem w612744 (m : ℕ) : 4 * (m + 1) ^ 2 ≤ (m + 2) ^ (m + 2) := by
  rcases m with _ | _ | m
  · norm_num
  · norm_num
  · have h : (m + 4) ^ 4 ≤ (m + 4) ^ (m + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 4 * (m + 3) ^ 2 ≤ (m + 4) ^ 4 := by
      have a : 4 ^ 2 ≤ (m + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have b : (m + 3) ^ 2 ≤ (m + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have e : (m + 4) ^ 4 = (m + 4) ^ 2 * (m + 4) ^ 2 := by ring
      rw [e]
      calc 4 * (m + 3) ^ 2 ≤ 4 ^ 2 * (m + 4) ^ 2 := Nat.mul_le_mul (by norm_num) b
        _ ≤ (m + 4) ^ 2 * (m + 4) ^ 2 := Nat.mul_le_mul_right _ a
    simpa [add_assoc] using h2.trans h

theorem w632534 {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G (G (G b)) ≤ G' b := by
  refine le_trans ?_ (hG.2 b)
  rw [show 99 = 96 + 3 from rfl, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (w424165 hG.1) 96 (G^[3] b)

theorem v022012 {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : G (G (4 * (n + 1) ^ 2)) ≤ G' n := by
  have h : 4 * (n + 1) ^ 2 ≤ G n := (w612744 n).trans (hG.1.2 n)
  exact (hG.1.1 (hG.1.1 h)).trans (w632534 hG n)

theorem v159485 {G G' : ℕ → ℕ} (hG : Lift G G') {N n : ℕ} (hN : N ≤ n) (d : ℕ) :
    G (4 * (n + 1) ^ 2 + d) + G N * d ≤ G' (n + d) := by
  have hm : 4 * (n + 1) ^ 2 + d ≤ G (n + d) :=
    (by nlinarith : 4 * (n + 1) ^ 2 + d ≤ 4 * (n + d + 1) ^ 2).trans
      ((w612744 (n + d)).trans (hG.1.2 (n + d)))
  have h1 : G (4 * (n + 1) ^ 2 + d) ≤ G (G (n + d)) := hG.1.1 hm
  have h2 : G N * d ≤ G (n + d) * G (n + d) :=
    Nat.mul_le_mul (hG.1.1 (by omega)) ((by omega : d ≤ n + d).trans (w424165 hG.1 _))
  have h3 := (w205599 hG.1 (G (n + d))).2
  have h4 := (w205599 hG.1 (G (G (n + d)))).1
  exact (Nat.add_le_add h1 (h2.trans h3)).trans (h4.trans (w632534 hG _))

end w335817

open w335817 in
theorem w942175 : w065694 := by
  intro euler G G' hG quot w683356 w475112 S lead n hl hn hρ F _ _ x v hyp hnx
  classical
  have w091544 : card (S.v810589 lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ w868765).trans hn
  have hsize : card (S.v810589 lead ⊕ S.ν) + card (v696134 S) ≤ 4 * (n + 1) ^ 2 := by
    have h : card (v696134 S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [v696134, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have w099264 : ∀ i, v992012 (4 * (n + 1) ^ 2) (w297194 lead i) := fun i => by
    have h0 := w010845 (hρ i) hn
    have h1 := (w439130.w966260.w930355.w848758 _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (w754557 lead) h0
      (w195569 lead)
    exact w586498 h1 (by nlinarith)
  have hentry : ∀ k, v992012 (4 * (n + 1) ^ 2) (w015405 lead x k) ∧
      v992012 (4 * (n + 1) ^ 2) (w019561 lead x k) := fun k => by
    have hc : v992012 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.v810589 lead ⊕ S.ν) ℤ) := w191211 (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [w015405, w019561, h, ↓reduceIte]
      exact ⟨w586498 hc (by omega), w586498 (w191211 (c := 1) (by norm_num)) (by omega)⟩
    · simp only [w015405, w019561, h, ↓reduceIte]
      have hm := (w439130.w966260.w930355.w848758 _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (w195569 lead k.2.1)
      have ha := (w439130.w966260.w930355.w848758 _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (w195569 lead k.1) hm
      exact ⟨w586498 ha (by omega), w586498 (w195569 lead k.2.1) (by omega)⟩
  obtain ⟨a, b, ha, hb, w618899⟩ := w683356 S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2) (S.v810589 lead) S.ν (v696134 S) (w297194 lead) (w015405 lead x) (w019561 lead x)
      hsize w099264 hentry F (x ∘ v710062 lead) (fun s m => v s.1 (v710062 lead m)) (w427344 x) (w223802 x v)
      (w476602 hyp hnx) (w548734 hnx) (w943876 hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2).trans (w424165 hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := w475112 S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (v022012 hG n), fun α => (hs.2.2 α).trans (v022012 hG n)⟩, hx⟩
  · right
    have hf := hfr (fun w => w764696 lead (a w)) (fun w => w764696 lead (b w)) ha hb
    have heq : w449595 (w015344 (w427344 x) (w223802 x v)) (fun I s => w427344 x (I s))
        (fun w => w764696 lead (a w)) (fun w => w764696 lead (b w)) =
        w449595 (S.w105166 lead x v) (S.w794167 lead x) a b :=
      rfl
    rw [heq] at hf
    have hT : 0 ≤ ∑ b, w485692 S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ v710062 lead) l) ≤ n * ∑ b, w485692 S.β x b := by
      calc _ ≤ ∑ _l : S.v810589 lead ⊕ S.ν, ∑ b, w485692 S.β x b :=
            Finset.sum_le_sum fun l _ => w121863 euler hl hyp hnx _
        _ = card (S.v810589 lead ⊕ S.ν) * ∑ b, w485692 S.β x b := by simp
        _ ≤ n * ∑ b, w485692 S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast w091544) hT
    have w762077 : (1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1)) * (n * ∑ b, w485692 S.β x b) ≤
        1 / ((n : ℝ) + 1) * ∑ b, w485692 S.β x b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h : (n : ℝ) * (n + 1) ≤ ((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1 := by
        push_cast
        nlinarith
      nlinarith
    have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
      apply Real.log_nonneg
      have h := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast h
    have hc : ((G (4 * (n + 1) ^ 2 + finrank ℚ F) : ℕ) : ℝ) + (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤
        G' (n + finrank ℚ F) := by
      exact_mod_cast v159485 hG hn (finrank ℚ F)
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1))
    have hd : (finrank ℚ F : ℝ) ≤ finrank ℚ F * (1 + Real.log |(discr F : ℝ)|) := by
      nlinarith [(Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ finrank ℚ F)]
    have w736210 : (0 : ℝ) ≤ G (card (S.σ ⊕ S.ν)) := Nat.cast_nonneg _
    have w916902 := mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have w779249 := mul_le_mul_of_nonneg_left hd w736210
    simp only [System.rhs]
    nlinarith

end w439130.V.w618655.w798481
