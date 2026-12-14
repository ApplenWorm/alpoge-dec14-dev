module
public import P.M48473
public import P.M00841
public import P.M75935

@[expose] public section

open scoped BigOperators
namespace w883580
open w357961 w357961.w080701

namespace w169977
variable (L : w169977)

theorem w515350 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B := by
  unfold v780494
  exact MeasureTheory.measureReal_mono fun ω hω => h ω hω

theorem w370327 (s : Finset ℕ) (A : ℕ → w131897 → Prop) :
    v780494 (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, v780494 (A k) := by
  unfold v780494
  have h : {ω | ∃ k ∈ s, A k ω} = ⋃ k ∈ s, {ω | A k ω} := by
    ext ω
    simp
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le _ _

theorem w588929 (a : ℤ) {c d : ℤ} (hc : 0 < c) (hd : 0 < d) : a % (c * d) / c = a / c % d := by
  conv_rhs => rw [← Int.mul_ediv_add_emod a (c * d)]
  rw [show c * d * (a / (c * d)) + a % (c * d) = a % (c * d) + c * (d * (a / (c * d))) by ring,
    Int.add_mul_ediv_left _ _ hc.ne', Int.add_mul_emod_self_left]
  have h0 : 0 ≤ a % (c * d) / c := Int.ediv_nonneg (Int.emod_nonneg _ (mul_pos hc hd).ne') hc.le
  have h1 : a % (c * d) / c < d := by
    apply Int.ediv_lt_of_lt_mul hc
    have := Int.emod_lt_of_pos a (mul_pos hc hd)
    linarith [mul_comm c d]
  exact (Int.emod_eq_of_lt h0 h1).symm

theorem w083346 {j : ℕ} (hj : j < L.N) : ∃ g : w328301,
    (∀ k < L.n, w205776 g (L.X k) = v156606 (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * w136914 (L.w007812 j) ω)) ∧
      w205776 g L.Z = L.w065886 j := by
  let V' : w131897 → L.w383603 × L.w375784 := fun ω =>
    ((fun k : Fin L.n => v156606 (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * w136914 (L.w007812 j) ω) ω), L.w065886 j ω)
  have hV := L.w341011
  have hV' : w369767 V' := by
    obtain ⟨hE, -, hi⟩ := w250976.mp (L.w566750 hj)
    have := (Indep.w381272 hE hi fun r : L.w104937 => Equiv.addRight
      ((fun k : Fin L.n => (((L.q₀ : ℤ) ^ (L.n - k) * (r.val : ℤ) : ℤ) :
        ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))), (0 : L.w375784))).1
    convert this using 1
    funext ω
    refine Prod.ext ?_ ?_
    · rfl
    · exact (add_zero _).symm
  obtain ⟨g, hg⟩ := conj' hV.1 hV'.1 (w063112.w664926 hV hV')
  refine ⟨g, fun k hk => ?_, ?_⟩
  · funext ω
    exact congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  · funext ω
    exact congrArg Prod.snd (congrFun hg ω)

def V (j k : ℕ) : w131897 → ℤ := fun ω => (L.q₀ : ℤ) ^ (L.n - k) * w136914 (L.w007812 j) ω

theorem w934726 : (L.s : ℤ) = (L.v657442 : ℤ) * (L.q₀ : ℤ) := by
  have := L.w773154
  simp only [s, v657442]
  push_cast
  rw [← pow_succ]
  congr 1
  omega

theorem w479435 {k : ℕ} (hk : k ≤ L.n) :
    (L.s : ℤ) ^ k * (L.q₀ : ℤ) ^ (L.n - k) = (L.q₀ : ℤ) ^ L.n * (L.v657442 : ℤ) ^ k := by
  rw [L.w934726, mul_pow, mul_assoc, ← pow_add, show k + (L.n - k) = L.n by omega]
  ring

theorem w082357 : (L.M 0 : ℤ) = (L.q₀ : ℤ) ^ L.n * (L.w449001 : ℤ) := by
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by have := L.w773154; omega)
  have he : 2 * L.b * (L.n - 0) + L.b₀ = L.n + (2 * L.b * L.n + L.b₀ - L.n) := by
    rw [Nat.sub_zero]
    omega
  simp only [M, w449001]
  rw [he, pow_add]
  push_cast
  ring

theorem v385934 {j : ℕ} {g : w328301} (hg : (∀ k < L.n, w205776 g (L.X k) = v156606 (L.X k) (L.V j k)) ∧ w205776 g L.Z = L.w065886 j)
    (ω : w131897) (hω : ∀ k ∈ Finset.range L.n, w136914 (v156606 (L.X k) (L.V j k)) ω = w136914 (L.X k) ω + L.V j k ω) :
    w205776 g (fun ω => L.w641148 0 ω / (L.q₀ : ℤ) ^ L.n) ω = w136914 (L.w249891 j) ω := by
  have w190203 : (0 : ℤ) < (L.q₀ : ℤ) := by exact_mod_cast L.q₀.2.pos
  have hX : ∀ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * w136914 (L.X k) (g.1.symm ω) =
      (L.s : ℤ) ^ k * w136914 (L.X k) ω + (L.q₀ : ℤ) ^ L.n * ((L.v657442 : ℤ) ^ k * w136914 (L.w007812 j) ω) := by
    intro k hk
    have h1 := congrFun (hg.1 k (Finset.mem_range.mp hk)) ω
    have h2 : w136914 (L.X k) (g.1.symm ω) = w136914 (v156606 (L.X k) (L.V j k)) ω := by
      simp only [w136914]
      rw [← h1]
      rfl
    rw [h2, hω k hk]
    simp only [V]
    rw [mul_add, ← mul_assoc, L.w479435 (Finset.mem_range.mp hk).le]
    ring
  have w512847 : w136914 L.Z (g.1.symm ω) = w136914 (L.w065886 j) ω := by
    have h1 := congrFun hg.2 ω
    simp only [w136914]
    rw [← h1]
    rfl
  show L.w641148 0 (g.1.symm ω) / (L.q₀ : ℤ) ^ L.n = _
  have hsum : ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * w136914 (L.X k) (g.1.symm ω) +
      (L.s : ℤ) ^ L.n * w136914 L.Z (g.1.symm ω) =
      ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * w136914 (L.X k) ω +
        (L.q₀ : ℤ) ^ L.n * (L.ρ * w136914 (L.w007812 j) ω + (L.v657442 : ℤ) ^ L.n * w136914 (L.w065886 j) ω) := by
    rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, w512847]
    have hs := L.w479435 (le_refl L.n)
    rw [Nat.sub_self, pow_zero, mul_one] at hs
    rw [hs]
    simp only [ρ]
    ring
  set W := ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * w136914 (L.X k) ω with w591657
  have w465315 : (0 : ℤ) < (L.w449001 : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L.w449001)
  have lhs : L.w641148 0 (g.1.symm ω) / (L.q₀ : ℤ) ^ L.n =
      (W / (L.q₀ : ℤ) ^ L.n + (L.ρ * w136914 (L.w007812 j) ω + (L.v657442 : ℤ) ^ L.n * w136914 (L.w065886 j) ω)) % (L.w449001 : ℤ) := by
    rw [L.w733892, hsum, L.w082357, w588929 _ (pow_pos w190203 _) w465315,
      Int.add_mul_ediv_left _ _ (pow_pos w190203 _).ne']
  have hW : L.w376745 (L.w060009 ω) = W / (L.q₀ : ℤ) ^ L.n := by
    unfold w376745
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => (L.s : ℤ) ^ i * w136914 (L.X i) ω) L.n
  have rhs : w136914 (L.w249891 j) ω =
      (W / (L.q₀ : ℤ) ^ L.n + (L.ρ * w136914 (L.w007812 j) ω + (L.v657442 : ℤ) ^ L.n * w136914 (L.w065886 j) ω)) % (L.w449001 : ℤ) := by
    show (((L.w249891 j ω).val : ℕ) : ℤ) = _
    rw [show L.w249891 j ω = ((L.w376745 (L.w060009 ω) + L.ρ * w136914 (L.w007812 j) ω + (L.v657442 : ℤ) ^ L.n * w136914 (L.w065886 j) ω : ℤ) :
      ZMod L.w449001) from rfl, ZMod.val_intCast, hW, add_assoc]
  exact lhs.trans rhs.symm

theorem w995463 {j k : ℕ} (hj : j < L.N) (hk : k < L.n) :
    v780494 (fun ω => w136914 (v156606 (L.X k) (L.V j k)) ω ≠ w136914 (L.X k) ω + L.V j k ω) ≤ 1 / (L.u : ℝ) := by
  obtain ⟨w178899, -, hi⟩ := w250976.mp L.w154117
  have hU : w369767 (L.X k) := (w834876.mp w178899).1 ⟨k, hk⟩
  have hI : Indep (L.X k) (L.V j k) := hi.mono (fun ω ω' h => congrFun h ⟨k, hk⟩) fun ω ω' h => by
    have := congrFun h ⟨j, hj⟩
    simp only [w873598, Prod.mk.injEq] at this
    simp only [V, w136914, this.1]
  have w094685 : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  have w480655 : (0 : ℝ) < ((L.q₀ : ℕ) : ℝ) := by linarith
  have hb : ∀ ω, |((L.V j k ω : ℤ) : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) ^ (L.n - k) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
    intro ω
    have h := w526256 (L.w007812 j) ω
    have h0 : (0 : ℝ) ≤ (w136914 (L.w007812 j) ω : ℝ) := by exact_mod_cast h.1
    have h1 : (w136914 (L.w007812 j) ω : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by exact_mod_cast h.2.le
    simp only [V]
    push_cast
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg w480655.le _) h0)]
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg w480655.le _)
  refine (w401992 hU hI hb).trans ?_
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by have := L.w773154; omega)
  have h3 := L.w903563
  rw [div_le_div_iff₀ (by push_cast; exact pow_pos w480655 _) (by push_cast; exact pow_pos w480655 _), one_mul]
  push_cast
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ w094685 (by omega)

theorem w957724 {j : ℕ} (hj : j < L.N) {g : w328301}
    (hg : (∀ k < L.n, w205776 g (L.X k) = v156606 (L.X k) (L.V j k)) ∧ w205776 g L.Z = L.w065886 j) :
    v780494 (fun ω => w205776 g (fun ω => L.w641148 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ w136914 (L.w249891 j) ω) ≤
      ((L.n : ℝ) + 2) / L.u := by
  have h1 : v780494 (fun ω => w205776 g (fun ω => L.w641148 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ w136914 (L.w249891 j) ω) ≤
      v780494 (fun ω => ∃ k ∈ Finset.range L.n, w136914 (v156606 (L.X k) (L.V j k)) ω ≠ w136914 (L.X k) ω + L.V j k ω) := by
    refine w515350 fun ω w713276 => ?_
    by_contra hno
    push_neg at hno
    exact w713276 (L.v385934 hg ω hno)
  refine h1.trans ((w370327 _ _).trans ?_)
  calc ∑ k ∈ Finset.range L.n, v780494 (fun ω => w136914 (v156606 (L.X k) (L.V j k)) ω ≠ w136914 (L.X k) ω + L.V j k ω)
      ≤ ∑ _k ∈ Finset.range L.n, 1 / (L.u : ℝ) :=
        Finset.sum_le_sum fun k hk => L.w995463 hj (Finset.mem_range.mp hk)
    _ = (L.n : ℝ) / L.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ((L.n : ℝ) + 2) / L.u := by gcongr <;> linarith

theorem w235487 : ∃ (g : ℕ → w328301) (Y : ℕ → w131897 → ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n))),
    (∀ j < L.N, (∀ k < L.n, w205776 (g j) (L.X k) =
        v156606 (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * w136914 (L.w007812 j) ω)) ∧ w205776 (g j) L.Z = L.w065886 j) ∧
      w369767 (fun ω (j : Fin L.N) => Y j ω) ∧
      ∀ j < L.N, v780494 (fun ω => w205776 (g j) (fun ω => L.w641148 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ w136914 (Y j) ω) ≤
        ((L.n : ℝ) + 2) / L.u := by
  have hg : ∀ j : ℕ, ∃ g : w328301, j < L.N →
      (∀ k < L.n, w205776 g (L.X k) = v156606 (L.X k) (L.V j k)) ∧ w205776 g L.Z = L.w065886 j := by
    intro j
    by_cases hj : j < L.N
    · obtain ⟨g, hg⟩ := L.w083346 hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  exact ⟨g, L.w249891, fun j hj => hg j hj, L.w787267, fun j hj => L.w957724 hj (hg j hj)⟩

end w169977
end w883580
