import Mathlib

noncomputable section

open MvPolynomial Matrix

namespace w675311.D.w645496

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def w727035 (f : Matrix ι ι ℚ → ℚ) : Prop := ∃ P : MvPolynomial (ι × ι) ℚ, ∀ g, f g = eval (fun u => g u.1 u.2) P

theorem w091414 {σ τ : Type} (z : σ → ℚ) (u : τ → MvPolynomial σ ℚ) (Q : MvPolynomial τ ℚ) :
    eval z (aeval u Q) = eval (fun j => eval z (u j)) Q := comp_aeval_apply u (aeval z) Q

theorem v279909 (G : Set (Matrix ι ι ℚ)) (mul : ∀ a ∈ G, ∀ b ∈ G, a * b ∈ G) (S : Set ℚ) (inf : S.Infinite)
    (dg : ∀ d : ι → ℚ, (∀ i, d i ∈ S) → diagonal d ∈ G) (w514042 : ∀ i j, i ≠ j → ∀ c ∈ S, transvection i j c ∈ G) (g : Matrix ι ι ℚ) :
    ∀ f, w727035 f → (∀ a ∈ G, f a = 0) → f g = 0 := by
  have par : ∀ (σ : Type) (M : Matrix ι ι (MvPolynomial σ ℚ)), (∀ x : σ → ℚ, (∀ i, x i ∈ S) → M.map (eval x) ∈ G) →
      ∀ x f, w727035 f → (∀ a ∈ G, f a = 0) → f (M.map (eval x)) = 0 := fun σ M h x f ⟨P, e⟩ v => by
    have k : ∀ y, f (M.map (eval y)) = eval y (aeval (fun u : ι × ι => M u.1 u.2) P) := fun y => by simp only [e, w091414, map_apply]
    have : aeval (fun u : ι × ι => M u.1 u.2) P = 0 := MvPolynomial.funext_set (fun _ => S) (fun _ => inf) fun y m =>
      by rw [← k, map_zero]; exact v _ (h y fun i => m i trivial)
    rw [k, this, map_zero]
  have sub : ∀ f, w727035 f → ∀ a b, w727035 fun x => f (a * x * b) := fun f ⟨P, e⟩ a b =>
    ⟨aeval (fun u : ι × ι => ∑ l, (∑ k, C (a u.1 k) * X (k, l)) * C (b l u.2)) P, fun x => by rw [w091414]; simp [e, mul_apply]⟩
  refine diagonal_transvection_induction (fun g => ∀ f, w727035 f → (∀ a ∈ G, f a = 0) → f g = 0) g (fun d _ => ?_) (fun t => ?_)
    fun a b ha hb f p v => ?_
  · have e : ∀ x : ι → ℚ, (diagonal X).map (eval x) = diagonal x := fun x => by simp [diagonal_map]
    exact e d ▸ par ι (diagonal X) (fun x m => (e x).symm ▸ dg x m) d
  · have e : ∀ x : Unit → ℚ, (transvection t.i t.j (X ())).map (eval x) = transvection t.i t.j (x ()) := fun x => by
      ext u v
      simp [transvection, one_apply, single_apply, apply_ite (eval x)]
    have := par Unit _ (fun x m => (e x).symm ▸ w514042 _ _ t.hij _ (m ())) fun _ => t.c
    rwa [e] at this
  · simpa using ha _ (sub f p 1 b) fun x m => by
      simpa using hb _ (sub f p x 1) fun y k => by simpa using v _ (mul x m y k)

theorem w738747 (R : Subring ℚ) (h : (2 : ℚ)⁻¹ ∈ R) (g : Matrix ι ι ℚ) : ∀ f, w727035 f →
    (∀ a : Matrix ι ι ℚ, (∃ a', a * a' = 1 ∧ ∀ i j, a i j ∈ R ∧ a' i j ∈ R) → f a = 0) → f g = 0 := by
  have t : ∀ n : ℕ, (2 : ℚ) ^ n ∈ R := fun n => pow_mem (natCast_mem R 2) n
  refine v279909 {a | ∃ a', a * a' = 1 ∧ ∀ i j, a i j ∈ R ∧ a' i j ∈ R} ?_ (Set.range fun n : ℕ => (2 : ℚ) ^ n)
    (Set.infinite_range_of_injective (pow_right_injective₀ two_pos (by norm_num))) (fun d m => ?_) ?_ g
  · rintro a ⟨a', a1, a2⟩ b ⟨b', w747348, w583709⟩
    exact ⟨b' * a', by rw [mul_assoc, ← mul_assoc b, w747348, one_mul, a1], fun i j =>
      ⟨sum_mem fun k _ => mul_mem (a2 i k).1 (w583709 k j).1, sum_mem fun k _ => mul_mem (w583709 i k).2 (a2 k j).2⟩⟩
  · choose n hn using m
    obtain rfl := funext hn
    refine ⟨diagonal fun i => (2 : ℚ)⁻¹ ^ n i, by simp, fun i j => ?_⟩
    simp only [diagonal_apply]
    split_ifs
    exacts [⟨t _, pow_mem h _⟩, ⟨zero_mem R, zero_mem R⟩]
  · rintro i j n _ ⟨k, rfl⟩
    have e : ∀ c ∈ R, ∀ u v, transvection i j c u v ∈ R := fun c m u v => by
      simp only [transvection, Matrix.add_apply, one_apply, single_apply]
      refine add_mem ?_ ?_ <;> split_ifs
      exacts [one_mem R, zero_mem R, m, zero_mem R]
    exact ⟨transvection i j (-2 ^ k), by rw [transvection_mul_transvection_same _ _ n, add_neg_cancel, transvection_zero],
      fun u v => ⟨e _ (t k) u v, e _ (neg_mem (t k)) u v⟩⟩

theorem v224196 {κ : Type} [Fintype κ] [DecidableEq κ] (R : Subring ℚ) (h : (2 : ℚ)⁻¹ ∈ R) (P : MvPolynomial (ι × ι ⊕ κ × κ) ℚ)
    (v : ∀ (a : Matrix ι ι ℚ) (b : Matrix κ κ ℚ), (∃ a', a * a' = 1 ∧ ∀ i j, a i j ∈ R ∧ a' i j ∈ R) →
      (∃ b', b * b' = 1 ∧ ∀ i j, b i j ∈ R ∧ b' i j ∈ R) → eval (Sum.elim (fun u => a u.1 u.2) fun u => b u.1 u.2) P = 0) : P = 0 := by
  have k : ∀ (a : Matrix ι ι ℚ) (b : Matrix κ κ ℚ), eval (Sum.elim (fun u => a u.1 u.2) fun u => b u.1 u.2) P = 0 := fun a b => by
    let f := fun (a : Matrix ι ι ℚ) (b : Matrix κ κ ℚ) => eval (Sum.elim (fun u => a u.1 u.2) fun u => b u.1 u.2) P
    have p1 : w727035 (f · b) := ⟨aeval (Sum.elim X fun u => C (b u.1 u.2)) P, fun a =>
      Eq.trans (congrArg (eval · P) (by ext (u | u) <;> simp)) (w091414 _ _ _).symm⟩
    have p2 : ∀ a, w727035 (f a) := fun a => ⟨aeval (Sum.elim (fun u => C (a u.1 u.2)) X) P, fun b =>
      Eq.trans (congrArg (eval · P) (by ext (u | u) <;> simp)) (w091414 _ _ _).symm⟩
    have q : ∀ a, _ → f a b = 0 := fun a m => w738747 R h b (f a) (p2 a) fun b k => v a b m k
    exact w738747 R h a (f · b) p1 q
  refine MvPolynomial.funext fun x => ?_
  rw [map_zero, ← k (of fun i j => x (.inl (i, j))) (of fun i j => x (.inr (i, j)))]
  congr 2
  ext (u | u) <;> rfl

end w675311.D.w645496
