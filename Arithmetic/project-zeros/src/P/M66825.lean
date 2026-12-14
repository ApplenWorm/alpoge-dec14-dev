module

public import P.M36420

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w920300.w435477
open w357961 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem w017388 (N : ℕ) (y : 𝓞 L) (j : D) : b.repr ((N : 𝓞 L) * y) j = (N : ℤ) * b.repr y j := by
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]

theorem w908406 (G : w865716 b c) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (a : w778835 D ((G.q₀ : ℕ) ^ G.n)) (h : w778835 D M') :
    w687423.w436026 G M' hM (a, h) =
      w909024 b (G.M 0) (w136914 b a + ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * w136914 b h) := by
  funext j
  rw [w687423.w436026, w215969.w832339]
  have e : ((G.q₀ : ℕ) ^ G.n : 𝓞 L) = (((G.q₀ : ℕ) ^ G.n : ℕ) : 𝓞 L) := by push_cast; rfl
  simp only [w909024, e, map_add, Finsupp.add_apply, w017388, w577046]
  push_cast
  rfl

theorem w567659 (G : w865716 b c) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (y : w778835 D (G.M 0)) (j : D) :
    ((w687423.w436026 G M' hM).symm y).1 j =
      ZMod.castHom (hM ▸ dvd_mul_right _ _ : (G.q₀ : ℕ) ^ G.n ∣ G.M 0) _ (y j) := by
  set p := (w687423.w436026 G M' hM).symm y
  have hy : y = w687423.w436026 G M' hM p := (Equiv.apply_symm_apply _ y).symm
  rw [hy, w687423.w436026, w215969.w832339, map_natCast, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem w412551 (G : w865716 b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) :
    ∃ B : ℕ, (G.q₀ : ℕ) ^ G.n ∣ B ∧ G.v641011 = (B : 𝓞 L) := by
  refine ⟨∑ k ∈ Finset.range G.n, G.s ^ k * (G.q₀ : ℕ) ^ (G.n - k), Finset.dvd_sum fun k hk => ?_, ?_⟩
  · have hk : k ≤ G.n := (Finset.mem_range.1 hk).le
    have h1 : (G.q₀ : ℕ) ^ k ∣ G.s ^ k := by
      rw [w865716.s, ← pow_mul]
      exact Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left k (by have := G.w473216; omega))
    have h2 : (G.q₀ : ℕ) ^ G.n = (G.q₀ : ℕ) ^ k * (G.q₀ : ℕ) ^ (G.n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [h2]
    exact mul_dvd_mul_right h1 _
  · unfold w865716.v641011 w865716.v911147
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hπ, Finset.prod_const, Nat.card_Ico]

theorem w485966 (G : w865716 b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M']
    [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : w131897) :
    ((w687423.w436026 G M' hM).symm (w083008.top G j ω)).1 =
      ((w687423.w436026 G M' hM).symm (w083008.top G 0 ω)).1 := by
  obtain ⟨B, hB, hbe⟩ := w412551 G hπ
  have hS : (G.q₀ : ℕ) ^ G.n ∣ G.S :=
    Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left G.n (by have := G.w473216; omega))
  have key : ∀ i : ℕ, ∀ d : D, ((w687423.w436026 G M' hM).symm (w083008.top G i ω)).1 d =
      ((b.repr (w083008.lam G ω) d : ℤ) : ZMod ((G.q₀ : ℕ) ^ G.n)) := by
    intro i d
    rw [w567659]
    simp only [w083008.top, w909024, map_intCast, hbe, map_add, Finsupp.add_apply, w017388]
    rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff _ _).2 hB, (ZMod.natCast_eq_zero_iff _ _).2 hS]
    ring
  funext d
  rw [key j d, key 0 d]

theorem w591237 (G : w865716 b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hN : G.N = 2) (hn : 0 < G.n)
    (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    ∃ (g : ℕ → w328301) (E : w131897 → w778835 D ((G.q₀ : ℕ) ^ G.n)) (H : Fin 2 → w131897 → w778835 D M'),
      (∀ j < G.N, (∀ k < G.n, w205776 (g j) (G.X k) = fun ω => w251105 b (G.X k ω) (G.v911147 k * w136914 b (G.w007812 j ω))) ∧
        w205776 (g j) G.Z = G.w065886 j) ∧
      w369767 (fun ω => (E ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
      ∀ j : Fin 2, v780494 (fun ω => w205776 (g j.1) (fun ω => w909024 b (G.M 0) (G.w641148 0 ω)) ω ≠
        w909024 b (G.M 0) (w136914 b (E ω) + ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * w136914 b (H j ω))) ≤
        2 * G.n * Fintype.card D / G.u := by
  classical
  have hg : ∀ j : ℕ, ∃ g : w328301, j < G.N →
      (∀ k < G.n, w205776 g (G.X k) = fun ω => w251105 b (G.X k ω) (G.v911147 k * w136914 b (G.w007812 j ω))) ∧
        w205776 g G.Z = G.w065886 j := by
    intro j
    by_cases hj : j < G.N
    · obtain ⟨g, hg⟩ := w083008.w083346 G hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  refine ⟨g, w687423.w923981 G M' hM, fun j => w687423.w453373 G M' hM j.1,
    fun j hj => hg j hj, w687423.w932677 G hπ hN hn M' hM, ?_⟩
  intro j
  have hj : j.1 < G.N := by rw [hN]; exact j.2
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  have hd : (1 : ℝ) ≤ Fintype.card D := by
    have : Nonempty D := b.index_nonempty
    exact_mod_cast Fintype.card_pos
  calc v780494 (fun ω => w205776 (g j.1) (fun ω => w909024 b (G.M 0) (G.w641148 0 ω)) ω ≠
        w909024 b (G.M 0) (w136914 b (w687423.w923981 G M' hM ω) +
          ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * w136914 b (w687423.w453373 G M' hM j.1 ω)))
      ≤ v780494 (fun ω => ∃ k ∈ Finset.range G.n, w136914 b (w251105 b (G.X k ω) (G.v911147 k * w136914 b (G.w007812 j.1 ω))) ≠
          w136914 b (G.X k ω) + G.v911147 k * w136914 b (G.w007812 j.1 ω)) := by
        refine v724198.w344807 fun ω w713276 => ?_
        by_contra hno
        push_neg at hno
        apply w713276
        have hX : ∀ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * w136914 b (G.X k ((g j.1).1.symm ω)) =
            (G.s : 𝓞 L) ^ k * w136914 b (G.X k ω) + (G.s : 𝓞 L) ^ k * G.v911147 k * w136914 b (G.w007812 j.1 ω) := by
          intro k hk
          have h1 : G.X k ((g j.1).1.symm ω) = w251105 b (G.X k ω) (G.v911147 k * w136914 b (G.w007812 j.1 ω)) :=
            congrFun ((hg j.1 hj).1 k (Finset.mem_range.1 hk)) ω
          rw [h1, hno k hk]
          ring
        have w512847 : G.Z ((g j.1).1.symm ω) = G.w065886 j.1 ω := congrFun (hg j.1 hj).2 ω
        have hsum : w083008.lam G ((g j.1).1.symm ω) + (G.S : 𝓞 L) * w136914 b (G.Z ((g j.1).1.symm ω)) =
            w083008.lam G ω + G.v641011 * w136914 b (G.w007812 j.1 ω) + (G.S : 𝓞 L) * w136914 b (G.w065886 j.1 ω) := by
          unfold w083008.lam
          rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, w512847]
          unfold w865716.v641011
          rw [Finset.sum_mul]
        show w909024 b (G.M 0) (G.w641148 0 ((g j.1).1.symm ω)) = _
        rw [w083008.w400691 G, w147857, hsum, ← w908406 G M' hM]
        have hp : (w687423.w923981 G M' hM ω, w687423.w453373 G M' hM j.1 ω) =
            (w687423.w436026 G M' hM).symm (w083008.top G j.1 ω) :=
          Prod.ext (w485966 G hπ M' hM j.1 ω).symm rfl
        rw [hp, Equiv.apply_symm_apply]
        rfl
    _ ≤ ∑ k ∈ Finset.range G.n, 1 / (G.u : ℝ) :=
        (w083008.w370327 _ _).trans
          (Finset.sum_le_sum fun k hk => w083008.w995463 G hj (Finset.mem_range.1 hk))
    _ = (G.n : ℝ) / G.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 2 * G.n * Fintype.card D / G.u := by
        rw [div_le_div_iff_of_pos_right hu]
        have : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
        nlinarith

end w920300.w435477

end
