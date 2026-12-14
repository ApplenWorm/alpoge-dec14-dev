module
public import P.M08549
public import P.M08314
public import P.M51643
public import P.M99184
public import P.M64739
public import P.M40152
public import P.M85725
public import P.M85718
public import P.M31066
public import P.M59972

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961 w357961.w080701

namespace w083008

theorem w370327 {ι : Type} (s : Finset ι) (A : ι → w131897 → Prop) :
    v780494 (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, v780494 (A k) := by
  unfold v780494
  have h : {ω | ∃ k ∈ s, A k ω} = ⋃ k ∈ s, {ω | A k ω} := by
    ext ω
    simp
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le _ _

theorem w473373 {Γ Δ : Type} {V : w131897 → Γ} (hV : Loc V) (f : Γ → Δ) : Loc fun ω => f (V ω) := by
  obtain ⟨I, hI⟩ := hV
  exact ⟨I, fun x y h => congrArg f (hI h)⟩

end w083008

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace w865716
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

theorem w235487 {N₀ : ℕ} [NeZero N₀] (hN₀ : Nat.Coprime N₀ G.q₀) {A : ℝ} (hA : 0 ≤ A)
    (hnorm : (Ideal.absNorm (Ideal.span {G.v641011, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card D) :
    ∃ (g : ℕ → w328301) (Y : ℕ → w131897 → w778835 D N₀),
      (∀ j < G.N, (∀ k < G.n, w205776 (g j) (G.X k) = fun ω => w251105 b (G.X k ω) (G.v911147 k * w136914 b (G.w007812 j ω))) ∧
        w205776 (g j) G.Z = G.w065886 j) ∧
      w369767 (fun ω (j : Fin G.N) => Y j ω) ∧
      ∀ j < G.N, v780494 (fun ω => w205776 (g j) (fun ω => w909024 b N₀ (G.w641148 0 ω)) ω ≠ Y j ω) ≤
        (G.n : ℝ) / G.u + G.N * c ^ 2 * A * N₀ / G.M 0 := by
  have hg : ∀ j : ℕ, ∃ g : w328301, j < G.N →
      (∀ k < G.n, w205776 g (G.X k) = fun ω => w251105 b (G.X k ω) (G.v911147 k * w136914 b (G.w007812 j ω))) ∧
        w205776 g G.Z = G.w065886 j := by
    intro j
    by_cases hj : j < G.N
    · obtain ⟨g, hg⟩ := w083008.w083346 G hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  obtain ⟨rep, hrep⟩ := w083008.w087147 G hN₀ hA hnorm
  have hc1 : (1 : ℝ) ≤ c := G.law.one_le
  have w970366 : (0 : ℝ) ≤ c * A * N₀ := by positivity
  set B : ℕ := ⌊c * A * N₀⌋₊ with w332491
  have w684918 : ∀ r, w154501 b (rep r) ≤ B := fun r => Nat.le_floor (hrep r).2.2
  set T : w131897 → (Fin G.N → w778835 D (G.M 0)) := fun ω j => w083008.top G j ω with hT
  have hloc : Loc T := by
    choose I hI using fun j : Fin G.N => (w083008.w432124 G j.2).1
    refine ⟨Finset.univ.biUnion I, fun x y h => funext fun j => hI j fun i hi => h i ?_⟩
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_coe.1 hi⟩)
  set κ : (Fin G.N → w778835 D (G.M 0)) → (Fin G.N → w778835 D N₀) := fun a j => w909024 b N₀ (w136914 b (a j)) with hκ
  set τ : ℝ := G.N * (Fintype.card D * B / G.M 0) with w357142
  set t : (Fin G.N → w778835 D N₀) → (Fin G.N → w778835 D (G.M 0)) := fun i j => w909024 b (G.M 0) (rep (i j)) with w709570
  have w069565 : ∀ (j : Fin G.N) (x : 𝓞 L), w154501 b x ≤ B →
      v780494 (fun ω => w136914 b (w251105 b (w083008.top G j ω) x) ≠ w136914 b (w083008.top G j ω) + x) ≤
        Fintype.card D * B / G.M 0 := by
    intro j x hx
    have hU := w083008.w432124 G j.2
    have hi : Indep (w083008.top G j) (fun _ : w131897 => x) :=
      (v724198.w873154 hU.1).mono (fun _ _ h => h) (fun _ _ _ => rfl)
    exact w155340 b hU hi (fun _ => hx)
  have hinv : ∀ (i : Fin G.N → w778835 D N₀) (S : Set ((Fin G.N → w778835 D (G.M 0)) × Unit)),
      v780494 (fun ω => (T ω, ()) ∈ S) = v780494 (fun ω => (((T ω, ()) : _ × Unit).1 + t i, ((T ω, ()) : _ × Unit).2) ∈ S) :=
    fun i S => w083008.w664851 G (t := fun j => rep (i j)) (fun j => (hrep _).1) {a | (a, ()) ∈ S}
  have w626347 : ∀ i : Fin G.N → w778835 D N₀,
      v780494 (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠ κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i) ≤ τ := by
    intro i
    have h1 : v780494 (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠ κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i) ≤
        v780494 (fun ω => ∃ j ∈ (Finset.univ : Finset (Fin G.N)),
          w136914 b (w251105 b (w083008.top G j ω) (rep (i j))) ≠ w136914 b (w083008.top G j ω) + rep (i j)) := by
      refine v724198.w344807 fun ω w713276 => ?_
      by_contra hno
      push_neg at hno
      apply w713276
      funext j
      show w909024 b N₀ (w136914 b (w251105 b (w083008.top G j ω) (rep (i j)))) =
        w909024 b N₀ (w136914 b (w083008.top G j ω)) + i j
      rw [hno j (Finset.mem_univ _), w575385, (hrep _).2.1]
    refine h1.trans ((w083008.w370327 _ _).trans ?_)
    calc ∑ j ∈ (Finset.univ : Finset (Fin G.N)), v780494 (fun ω =>
          w136914 b (w251105 b (w083008.top G j ω) (rep (i j))) ≠ w136914 b (w083008.top G j ω) + rep (i j))
        ≤ ∑ _j ∈ (Finset.univ : Finset (Fin G.N)), (Fintype.card D * B / G.M 0 : ℝ) :=
          Finset.sum_le_sum fun j _ => w069565 j _ (w684918 _)
      _ = τ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hτ : (∑ i, v780494 (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠
      κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i)) / Fintype.card (Fin G.N → w778835 D N₀) ≤ τ := by
    have hpos : (0 : ℝ) < Fintype.card (Fin G.N → w778835 D N₀) := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hpos]
    calc (∑ i, v780494 (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠
          κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i))
        ≤ ∑ _i : Fin G.N → w778835 D N₀, τ := Finset.sum_le_sum fun i _ => w626347 i
      _ = τ * Fintype.card (Fin G.N → w778835 D N₀) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have w387345 := w980097 (fun ω => (T ω, ())) (w083008.w473373 hloc fun a => (a, ())) t hinv κ
    (Equiv.refl _) hτ
  obtain ⟨E, hE, -, w736808⟩ := v724198.w642039 (Z := fun _ : w131897 => ()) (V := fun ω => κ (T ω))
    (v724198.w307206 ()) (w083008.w473373 hloc κ) (τ := τ) (by
      intro S
      have h := le_trans (le_abs_self _) (w387345 {p | (p.2, p.1) ∈ S})
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
      have e1 : v780494 (fun ω => ((), κ (T ω)) ∈ S) =
          v780494 (fun ω => (κ ((T ω, ()) : _ × Unit).1, ((T ω, ()) : _ × Unit).2) ∈ {p | (p.2, p.1) ∈ S}) := rfl
      have e2 : (∑ x : Fin G.N → w778835 D N₀, v780494 (fun ω => ((), x) ∈ S)) =
          ∑ x : Fin G.N → w778835 D N₀, v780494 (fun ω => (x, ((T ω, ()) : _ × Unit).2) ∈ {p | (p.2, p.1) ∈ S}) := rfl
      rw [e1, e2]
      linarith)
  refine ⟨g, fun j ω => if h : j < G.N then E ω ⟨j, h⟩ else 0, fun j hj => hg j hj, ?_, ?_⟩
  · convert hE using 1
    funext ω j
    simp only [dif_pos j.2]
  · intro j hj
    have hbound : v780494 (fun ω => w205776 (g j) (fun ω => w909024 b N₀ (G.w641148 0 ω)) ω ≠
        (if h : j < G.N then E ω ⟨j, h⟩ else 0)) ≤
        v780494 (fun ω => ∃ k ∈ Finset.range G.n, w136914 b (w251105 b (G.X k ω) (G.v911147 k * w136914 b (G.w007812 j ω))) ≠
          w136914 b (G.X k ω) + G.v911147 k * w136914 b (G.w007812 j ω)) + v780494 (fun ω => E ω ≠ κ (T ω)) := by
      refine v724198.w268309 fun ω hW hC => ?_
      push_neg at hW hC
      rw [dif_pos hj, hC]
      have hX : ∀ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * w136914 b (G.X k ((g j).1.symm ω)) =
          (G.s : 𝓞 L) ^ k * w136914 b (G.X k ω) + (G.s : 𝓞 L) ^ k * G.v911147 k * w136914 b (G.w007812 j ω) := by
        intro k hk
        have h1 : G.X k ((g j).1.symm ω) = w251105 b (G.X k ω) (G.v911147 k * w136914 b (G.w007812 j ω)) :=
          congrFun ((hg j hj).1 k (Finset.mem_range.1 hk)) ω
        rw [h1, hW k hk]
        ring
      have w512847 : G.Z ((g j).1.symm ω) = G.w065886 j ω := congrFun (hg j hj).2 ω
      have hsum : w083008.lam G ((g j).1.symm ω) + (G.S : 𝓞 L) * w136914 b (G.Z ((g j).1.symm ω)) =
          w083008.lam G ω + G.v641011 * w136914 b (G.w007812 j ω) + (G.S : 𝓞 L) * w136914 b (G.w065886 j ω) := by
        unfold w083008.lam
        rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, w512847]
        unfold w865716.v641011
        rw [Finset.sum_mul]
      rw [not_ne_iff]
      show w909024 b N₀ (G.w641148 0 ((g j).1.symm ω)) = w909024 b N₀ (w136914 b (w083008.top G j ω))
      rw [w083008.w400691 G, hsum]
      rfl
    refine hbound.trans (add_le_add ?_ ?_)
    · refine (w083008.w370327 _ _).trans ?_
      calc ∑ k ∈ Finset.range G.n, v780494 (fun ω => w136914 b (w251105 b (G.X k ω) (G.v911147 k * w136914 b (G.w007812 j ω))) ≠
            w136914 b (G.X k ω) + G.v911147 k * w136914 b (G.w007812 j ω))
          ≤ ∑ _k ∈ Finset.range G.n, 1 / (G.u : ℝ) :=
            Finset.sum_le_sum fun k hk => w083008.w995463 G hj (Finset.mem_range.1 hk)
        _ = (G.n : ℝ) / G.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    · refine w736808.trans ?_
      have hM : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (G.M 0))
      have hd : (Fintype.card D : ℝ) ≤ c := G.law.card_le
      have hB : (B : ℝ) ≤ c * A * N₀ := Nat.floor_le w970366
      have w600512 : (Fintype.card D : ℝ) * B ≤ c ^ 2 * A * N₀ := by
        calc (Fintype.card D : ℝ) * B ≤ c * (c * A * N₀) :=
              mul_le_mul hd hB (Nat.cast_nonneg _) (by linarith)
          _ = c ^ 2 * A * N₀ := by ring
      calc τ = G.N * ((Fintype.card D : ℝ) * B) / G.M 0 := by rw [w357142]; ring
        _ ≤ G.N * (c ^ 2 * A * N₀) / G.M 0 := by gcongr
        _ = G.N * c ^ 2 * A * N₀ / G.M 0 := by ring

end w865716
end w883580.Field
