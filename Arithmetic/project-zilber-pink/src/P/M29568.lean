module

public import P.M72789

@[expose] public section

open Finset

namespace w357961.w417094

variable {V ι K M : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]

def v333374 (S : ι → (∀ v, Y v) → ℚ) (u : K → ι) : (∀ v, K → Y v) → ℚ :=
  w127807 (X := fun _ => Y) fun k => S (u k)

omit [∀ v, Fintype (X v)] in
theorem w206111 [Nonempty V] (T : (∀ v, Y v) → ℚ) : w356815 (0 : (∀ v, X v) → ℚ) T := by
  obtain ⟨w⟩ := ‹Nonempty V›
  exact ⟨fun _ _ _ => 0, fun x => by simp [w488702, prod_eq_zero (mem_univ w)]⟩

omit [DecidableEq K] [DecidableEq M] in
theorem w252295 [DecidableEq ι] {u : K → ι} {l : M → ι}
    (h : ∀ j, #{k | u k = j} ≤ #{m | l m = j}) :
    ∃ e : K → M, Function.Injective e ∧ ∀ k, l (e k) = u k := by
  have f : ∀ j, {k // u k = j} ↪ {m // l m = j} := fun j =>
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_subtype] using h j)).some
  exact ⟨_, (((Equiv.sigmaFiberEquiv u).symm.toEmbedding.trans (.sigmaMap (.refl _) f)).trans
    (Equiv.sigmaFiberEquiv l).toEmbedding).injective, fun k => (f _ ⟨k, rfl⟩).2⟩

theorem w539661 [Nonempty V] [DecidableEq ι] {S : ι → (∀ v, Y v) → ℚ} {y : ι → ∀ v, Y v}
    {t : ι → ℤ} (ht : ∀ j, S j (y j) = t j) {u : K → ι} {l : M → ι}
    (h : ∀ j, #{k | u k = j} ≤ #{m | l m = j}) :
    w356815 ((((∏ m, t (l m)).natAbs : ℕ) : ℚ) • v333374 S u) (v333374 S l) := by
  obtain ⟨e, he, w298783⟩ := w252295 h
  obtain ⟨c, hc⟩ : (∏ m ∈ (univ.image e)ᶜ, t (l m)) ∣ ((∏ m, t (l m)).natAbs : ℤ) :=
    Int.dvd_natAbs.2 (prod_dvd_prod_of_subset _ _ _ (subset_univ _))
  have h1 : w356815 (((∏ m ∈ (univ.image e)ᶜ, t (l m) : ℤ) : ℚ) • v333374 S u) (v333374 S l) := by
    refine w356815.sub' (fun v x => Function.extend e x fun m => y (l m) v) fun x => ?_
    simp only [v333374, w127807, Pi.smul_apply, smul_eq_mul]
    rw [← prod_compl_mul_prod (univ.image e), prod_image fun a _ b _ hab => he hab]
    push_cast
    congr 1
    · refine prod_congr rfl fun m hm => ?_
      have hm' : ¬∃ a, e a = m := by simpa using hm
      simp only [Function.extend_apply' _ _ _ hm', ht]
    · exact prod_congr rfl fun k _ => by simp only [he.extend_apply, w298783]
  rw [show ((∏ m, t (l m)).natAbs : ℚ) = (c : ℚ) * ((∏ m ∈ (univ.image e)ᶜ, t (l m) : ℤ) : ℚ) by
    rw [← Int.cast_mul, mul_comm c, ← hc, Int.cast_natCast], mul_smul]
  exact (w356815.w077417 c _).trans h1

def term {n L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (u : Fin n × Fin L → ι)
    (z : ∀ v, Fin n → Fin L → Y v) : ℚ :=
  v333374 S u fun v k => z v k.1 k.2

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] in
theorem w901470 [Fintype ι] (S : ι → (∀ v, Y v) → ℚ) (n L : ℕ) :
    w857491 n (w857491 L (∑ j, S j)) = ∑ u : Fin n × Fin L → ι, term S u := by
  funext z
  simp only [w857491, term, v333374, w127807, Finset.sum_apply]
  rw [← Fintype.prod_prod_type', Fintype.prod_sum]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] in
theorem w060024 {n L : ℕ} {S : ι → (∀ v, Y v) → ℚ} {t : ℝ} (ht : ∀ j y, |(S j y : ℝ)| ≤ t)
    (u : Fin n × Fin L → ι) (z) : |(term S u z : ℝ)| ≤ (t ^ L) ^ n := by
  simp only [term, v333374, w127807]
  push_cast
  rw [abs_prod]
  calc _ ≤ ∏ _k : Fin n × Fin L, t := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => ht _ _
    _ = (t ^ L) ^ n := by
      simp [pow_mul']

def v107907 [DecidableEq ι] {n L : ℕ} (u : Fin n × Fin L → ι) (j : ι) : Fin (L + 1) :=
  ⟨#{k | u k = j} / n,
    Nat.lt_succ_of_le (Nat.div_le_of_le_mul ((card_le_univ _).trans_eq (by simp)))⟩

abbrev v108763 [Fintype ι] [DecidableEq ι] {L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (b : ι → Fin (L + 1)) :
    (∀ v, (Σ j, Fin (b j + 1)) → Y v) → ℚ :=
  v333374 S (Sigma.fst : (Σ j, Fin (b j + 1)) → ι)

theorem w090227 [Nonempty V] [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, Y v) → ℚ}
    {y : ι → ∀ v, Y v} {t : ι → ℤ} (ht : ∀ j, S j (y j) = t j) {n L : ℕ} (hn : 0 < n)
    (u : Fin n × Fin L → ι) :
    w356815 ((((∏ m : Σ j, Fin (v107907 u j + 1), t m.1).natAbs ^ n : ℕ) : ℚ) • term S u)
      (w857491 n (v108763 S (v107907 u))) := by
  have hw := w539661 (l := fun p : Fin n × (Σ j, Fin (v107907 u j + 1)) => p.2.1) ht (u := u)
    fun j => calc #{k | u k = j} ≤ n * (#{k | u k = j} / n + 1) := (Nat.lt_mul_div_succ _ hn).le
      _ = #(univ : Finset (Fin n × Fin (v107907 u j + 1))) := by
        rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; rfl
      _ ≤ _ := card_le_card_of_injOn (fun q => (q.1, ⟨j, q.2⟩)) (by intro q _; simp)
        (by rintro ⟨i, r⟩ - ⟨i', r'⟩ - h; simp_all [Prod.ext_iff])
  simp only [Fintype.prod_prod_type, Fin.prod_const, Int.natAbs_pow] at hw
  refine (w356815.sub' (S := _ • term S u) (fun _ z k => z k.1 k.2) fun _ => rfl).trans
    (hw.trans (w356815.sub' (fun v w i m => w (i, m)) fun w => ?_))
  simp only [v333374, w127807, w857491]
  rw [Fintype.prod_prod_type]

theorem w369386 [Fintype ι] [DecidableEq ι] {c : ι → ℝ} (hc : ∀ j, 1 ≤ c j) (n L : ℕ)
    (b : ι → Fin (L + 1)) :
    (Fintype.card {u : Fin n × Fin L → ι // v107907 u = b} : ℝ) ≤
      ((∑ j, c j) ^ L / ∏ j, c j ^ (b j : ℕ)) ^ n := by
  have hc0 : ∀ j, 0 < c j := fun j => one_pos.trans_le (hc j)
  have key : ∀ u : Fin n × Fin L → ι, v107907 u = b → (∏ j, c j ^ (b j : ℕ)) ^ n ≤ ∏ k, c (u k) := by
    intro u hu
    subst hu
    rw [← prod_pow, ← prod_fiberwise' univ u c]
    refine prod_le_prod₀ (fun j _ => pow_nonneg (pow_nonneg (hc0 j).le _) _) fun j _ => ?_
    rw [prod_const, ← pow_mul]
    exact pow_le_pow_right₀ (hc j) (Nat.div_mul_le_self _ _)
  rw [div_pow, le_div_iff₀ (pow_pos (prod_pos fun j _ => pow_pos (hc0 j) _) n),
    Fintype.card_subtype, ← nsmul_eq_mul]
  calc _ ≤ ∑ u ∈ {u | v107907 u = b}, ∏ k, c (u k) :=
      card_nsmul_le_sum _ _ _ fun u hu => key u (mem_filter.1 hu).2
    _ ≤ ∑ u : Fin n × Fin L → ι, ∏ k, c (u k) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ =>
        prod_nonneg fun k _ => (hc0 _).le
    _ = _ := by rw [← Fintype.prod_sum fun (_ : Fin n × Fin L) j => c j]; simp [pow_mul']

variable {P Z : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] {A : P → Type}
  {A' : P ⊕ Z → Type}

def ev (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)) (x : ∀ p, A p) : ∀ v, A' v
  | .inl p => e p (x p)
  | .inr z => a₀ (.inr z)

theorem w826573 [∀ p, Fintype (A p)] [∀ v, Fintype (A' v)] (a₀ : ∀ v, A' v)
    (e : ∀ p, A p → A' (.inl p)) (s : Z → P) (R : (∀ v, A' v) → ℚ) :
    w356815 (fun x => R (ev a₀ e x)) (push (Sum.elim id s) R) := by
  refine w356815.sub' (fun p a => Function.update a₀ (.inl p) (e p a)) fun x => ?_
  simp only [push]
  congr 1
  funext v
  cases v <;> simp [ev, Function.update_apply]

end w357961.w417094
