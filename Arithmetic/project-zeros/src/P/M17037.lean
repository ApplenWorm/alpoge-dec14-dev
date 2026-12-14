module
public import P.M21911
public import P.M50857
public import P.M70759
public import P.M14346
public import P.M66825

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w446138
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.v705012

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w068157 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B := by
  unfold v780494
  exact measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem w116740 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (x : w778835 D q)
    (j : D) : b.repr (w136914 b x) j = ((x j).val : ℤ) := by
  rw [w883580.Field.w136914, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem w246398 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} [NeZero q]
    {t : 𝓞 L} (h : ∀ j, 0 ≤ b.repr t j ∧ b.repr t j < q) : w136914 b (w909024 b q t) = t := by
  apply b.repr.injective
  ext j
  rw [w116740 b]
  simp only [w909024]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h j).1 (h j).2]

theorem w413154 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {Q M' : ℕ} [NeZero Q]
    [NeZero M'] [NeZero (Q * M')] (x : w778835 D Q) (y : w778835 D M') :
    w136914 b (w909024 b (Q * M') (w136914 b x + (Q : 𝓞 L) * w136914 b y)) = w136914 b x + (Q : 𝓞 L) * w136914 b y := by
  apply w246398 b
  intro j
  have hQ : (Q : 𝓞 L) * w136914 b y = (Q : ℤ) • w136914 b y := by rw [zsmul_eq_mul]; push_cast; rfl
  rw [hQ, map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, w116740 b, w116740 b, smul_eq_mul]
  have hx : (x j).val < Q := ZMod.val_lt _
  have hy : (y j).val < M' := ZMod.val_lt _
  have hx' : ((x j).val : ℤ) < Q := by exact_mod_cast hx
  have hy' : ((y j).val : ℤ) + 1 ≤ M' := by exact_mod_cast hy
  refine ⟨by positivity, ?_⟩
  push_cast
  nlinarith [(Nat.cast_nonneg Q : (0 : ℤ) ≤ Q)]

theorem w771027 (E : w541013 L) (r : ℕ) (G : w865716 (E.w.v072991 1) E.w.w809109) (hq : (G.q₀ : ℕ) = E.P)
    (hn : G.n = r) (hN : G.N = 2) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hM : G.M 0 = E.top) (hr : 1 ≤ r)
    (w578864 : r ≤ ⌈E.Z ^ 5⌉₊) (hu : 2 * (G.n : ℝ) * Fintype.card E.w.D / G.u ≤ E.sc.τ / 4) :
    ∃ (g : Fin 2 → w328301) (Ê : w131897 → w778835 E.w.D (E.P ^ r)) (H : Fin 2 → w131897 → w778835 E.w.D (E.w430760 r)),
      (∀ j : Fin 2, ∀ k < G.n,
        w205776 (g j) (G.X k) = E.w.w425505 1 (G.X k) fun o => G.v911147 k * E.w.w623945 1 (G.w007812 j.1) o) ∧
      w369767 (fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
      ∀ j : Fin 2, v780494 (fun ω => E.w.w623945 1 (w205776 (g j) fun ω => w909024 (E.w.v072991 1) (G.M 0) (G.w641148 0 ω)) ω ≠
        E.w.w623945 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.w623945 1 (H j) ω) ≤ E.sc.τ / 4 := by
  have key : ∀ (Q : ℕ) [NeZero Q], (G.q₀ : ℕ) ^ G.n = Q → G.M 0 = Q * E.w430760 r →
      ∃ (g : Fin 2 → w328301) (Ê : w131897 → w778835 E.w.D Q) (H : Fin 2 → w131897 → w778835 E.w.D (E.w430760 r)),
        (∀ j : Fin 2, ∀ k < G.n,
          w205776 (g j) (G.X k) = E.w.w425505 1 (G.X k) fun o => G.v911147 k * E.w.w623945 1 (G.w007812 j.1) o) ∧
        w369767 (fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
        ∀ j : Fin 2, v780494 (fun ω => E.w.w623945 1 (w205776 (g j) fun ω => w909024 (E.w.v072991 1) (G.M 0) (G.w641148 0 ω)) ω ≠
          E.w.w623945 1 Ê ω + ((Q : ℕ) : 𝓞 L) * E.w.w623945 1 (H j) ω) ≤ E.sc.τ / 4 := by
    intro Q _ hQ w083861
    subst hQ
    obtain ⟨g, Ê, H, w495259, hunif, w201158⟩ :=
      w435477.w591237 G hπ hN (by omega) (E.w430760 r) w083861
    refine ⟨fun j => g j.1, Ê, H, fun j k hk => (w495259 j.1 (by rw [hN]; exact j.2)).1 k hk, hunif, fun j => ?_⟩
    refine le_trans (w068157 fun ω hA => ?_) ((w201158 j).trans hu)
    intro hB
    apply hA
    haveI : NeZero ((G.q₀ : ℕ) ^ G.n * E.w430760 r) := ⟨by rw [← w083861]; exact NeZero.ne _⟩
    show w136914 (E.w.v072991 1) (w205776 (g j.1) (fun ω => w909024 (E.w.v072991 1) (G.M 0) (G.w641148 0 ω)) ω) = _
    rw [hB, w083861]
    have h := w413154 (E.w.v072991 1) (Ê ω) (H j ω)
    push_cast at h ⊢
    exact h
  have hM' : G.M 0 = E.P ^ r * E.w430760 r := by
    rw [hM]
    unfold w541013.top w541013.w430760
    rw [← pow_add]
    congr 1
    omega
  exact key (E.P ^ r) (by rw [hq, hn]) hM'

theorem w043343 : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : w541013 L, E.v364617 c' →
    ∀ (m r : ℕ) (F : ℕ → w541013.w263970 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r →
      (r : ℝ) ≤ E.Z ^ 3 → E.v524605 m r F → Nonempty (w185903.w901491 E m r F c) := by
  intro c
  obtain ⟨c', hc'⟩ := w239516 (L := L) c
  refine ⟨c', fun E hE m r F hm1 w677183 hmn hr1 w449104 hF => ?_⟩
  obtain ⟨w501155, w833458⟩ := w997654 E hF
  obtain ⟨G, hq, hn, hN, hπ, hM, w604799, hadm⟩ := hc' E hE m r w501155 hm1 w677183 hmn hr1 w449104
  obtain ⟨C, hC⟩ := w833458 G.n (((G.q₀ : ℕ) : ℝ) * (1 - 1 / E.sc.T)) hn (by rw [hq])
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w578864 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h1 : (r : ℝ) ≤ E.Z ^ 5 := w449104.trans (pow_le_pow_right₀ w081952 (by norm_num))
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hu : 2 * (G.n : ℝ) * Fintype.card E.w.D / G.u ≤ E.sc.τ / 4 := by
    have w376869 := w604799.w432583
    have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
    have hd : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    rw [div_le_iff₀ hu0] at w376869 ⊢
    change 8 * ((G.n : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * G.u at w376869
    nlinarith
  obtain ⟨g, Ê, H, w495259, hunif, w763468⟩ := w771027 E r G hq hn hN hπ hM hr1 w578864 hu
  have w123776 : ∀ i ≤ G.n, w733139 E.w E.sc E.w229224 E.B m (C.w740982 i) := by
    intro i hi
    rw [hC i hi]
    have hFi : E.v524605 m i F :=
      ⟨hF.1, fun i' hi' => hF.2.1 i' (by omega), fun i' hi' => hF.2.2 i' (by omega)⟩
    exact ⟨hm1, hmn, E.g, E.w654594, E.w989337, w094313.w918175 E ⟨F, hFi, rfl⟩⟩
  exact ⟨⟨w501155, G, C, hq, hn, hN, hπ, hM, hC, w604799, w123776, hadm, g, w495259, Ê, H, hunif, w763468⟩⟩

end w920300.w446138

namespace w920300.w185903

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w043343 : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : w541013 L, E.v364617 c' →
    ∀ (m r : ℕ) (F : ℕ → w541013.w263970 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r →
      (r : ℝ) ≤ E.Z ^ 3 → E.v524605 m r F → Nonempty (w901491 E m r F c) :=
  w920300.w446138.w043343

end w920300.w185903

end
