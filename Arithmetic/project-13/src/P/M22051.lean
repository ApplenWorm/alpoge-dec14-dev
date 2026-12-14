import P.M24180

section

open scoped ENNReal
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module

variable {A : v746865} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : w585747 A F}
namespace w145946

theorem w473637 (h : w145946 (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (X Y : (B.pl ℓ).T.tov747052.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y := by
  set P := h.pow ℓ
  have hd : ((Fintype.card (Fin (finrank ℚ F)) : ℕ) : ℝ≥0∞) ≠ 0 := by
    simpa using (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have key := P.rel (B.op ℓ t X) (B.op ℓ t Y)
  rw [h.e_op, h.e_op] at key
  have base := P.rel X Y
  have hle := (A.pl ℓ).T.w112482 (v110816 ω t) (P.e ι X) (P.e ι Y)
  rw [← key, ← base] at hle
  exact (ENNReal.mul_le_mul_iff_right hd (ENNReal.natCast_ne_top _)).1 hle

theorem w259108 (h : w145946 (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (s : ℝ) {X : (B.pl ℓ).T.tov747052.Sub ι} (hX : X ∈ (B.pl ℓ).T.C ι) :
    B.op ℓ t ((B.pl ℓ).T.w857491 s X) = (B.pl ℓ).T.w857491 s (B.op ℓ t X) := by
  set P := h.pow ℓ
  apply (P.e κ).injective
  rw [h.e_op, P.w857491, P.w857491, h.e_op, ← w257410.w956639 (t := v110816 ω t) (hX := (P.mem X).1 hX)]

end w145946

end w439130.w906888

end

end

section

open scoped ENNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module

variable {A : v746865} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : w585747 A F}
namespace w585747

private theorem w296820 (B : w585747 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.tov747052.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤
        B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private theorem w532549 (B : w585747 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.tov747052.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.w687794 ℓ (0 : Matrix κ ι ℤ) S
  rw [v747052.Sub.w679744] at h
  simpa [w837720] using h

private theorem w806071 (B : w585747 A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι]
    [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.tov747052.Sub ι) :
    B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w532549]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)

omit [NumberField F] in
private theorem w407482 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) :
    Matrix.single k i a = w837720 (𝓞 F) (w051120 ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * w837720 (𝓞 F) (w051120 ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, w051120, w837720, hk, hi, @eq_comm _ k k', @eq_comm _ i i']

theorem w336883 (B : w585747 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.v776336 ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (w806071 B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (w806071 B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [w407482, B.op_mul, B.op_mul, B.w687794, B.w687794]
  have w908846 : (n.pt.1.pow ι).map (w051120 ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [v747052.Sub.w972527] using v747052.Sub.w458927 (w051120 ℤ fun _ : Unit => i) n.pt.1
  have w890153 := (w296820 B ℓ _ w908846).trans (hn (t k i))
  refine (v747052.Sub.v146988 _ w890153).trans ?_
  simpa [v747052.Sub.w972527] using v747052.Sub.w458927 (w051120 ℤ fun _ : Unit => k).transpose
      (n.pt.1.pow Unit)

end w585747

end w439130.w906888

end

end

section

open scoped ENNReal
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module

variable {A : v746865} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : w585747 A F}
namespace w145946

theorem w666613 (h : w145946 (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.w152852 y) :
    B.v776336 ℓ ((B.pl ℓ).v885041 y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have w215440 := v.w255624 y.w219048 (w560912.w083121 hy.1 _)
  change B.op ℓ t (v.w893878 y.w219048).pt.1 ≤ (v.w893878 y.w219048).pt.1
  set N := (v.w893878 y.w219048).pt.1
  have hS : ∀ S, B.op ℓ t (v.w199037 S) ≤ v.w199037 S := fun S => by
    rw [← B.w922226 ℓ S]
    refine (B.w432884 ℓ t S).trans (B.w199037 ℓ |>.monotone ?_)
    have ht : v341367 t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, v341367]
    rw [ht]
    exact (v747052.Sub.w605169 _ _ S).trans_eq (v747052.Sub.v117787 S)
  have hC : ∀ S, B.op ℓ t (v.w199037 S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.w944867 _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.w857491 (-β) (v.w199037 (y.w219048.step β))) ≤ N := fun β => by
    rw [h.w259108 ℓ t (-β) (v.pure _).1]
    exact ((v.T.w369498 (-β) (hC _) (v.pure _).1).2 (hS _)).trans (w215440.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 w215440
  have h2 := (v747052.Sub.v144200 (v110816 ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β

end w145946

end w439130.w906888

end

end
