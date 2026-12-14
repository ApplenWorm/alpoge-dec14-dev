import P.M23069
import P.M72281
import P.M37084

namespace w595962

open Matrix NumberField Module w814108 w217432 w357067 w357067.w664428 w892023

def w317858 (b n h : ℕ) : Prop := w024036 b n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  w957564 Λ Ω ∧ w450381 h Ω ∧ w836993 (w382696 Ω) j ∧ w687449 j (-J _ ℤ) h

attribute [local irreducible] Computable in
theorem w099141 : ∃ H : (ℕ × ℕ) × ℕ → ℕ, Computable H ∧ ∀ M C, w528229 M C → (∀ g, w586307 g ∣ M g) →
    ∀ b m D n, w032286 (w401342 b + m) = D → (∀ g ≤ 32 * b, M g ≤ m) → (∀ g ≤ 32 * b, ∀ d ≤ D, C g d ≤ n) →
      (∀ g ≤ 32 * b, M g ^ g * M g ^ g * (M g ^ g * M g ^ g) ≤ n) → w317858 b n (H ((n, b), D)) := by
  obtain ⟨S, hS, s⟩ := v343273
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((w227343 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, w217432.w686899.w980339 (w217432.w686899.map w935250 (w217432.w686899.v563674 .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : (ℕ × ℕ) × ℕ → ℕ, Computable Y ∧ ∀ n b D, Y ((n, b), D) =
      w352827 D * (w871670 b n * (w871670 b n).factorial + w871670 b n + 1) := by
    have w130284 := w571240
    have cp : Computable w401342 := by
      unfold w401342
      fun_prop
    obtain ⟨P, w593578, p⟩ : ∃ P : ℕ × ℕ → ℕ, Computable P ∧ ∀ n b, w871670 b n = P (n, b) := by
      unfold w871670
      generalize w352827 = τ, w401342 = d at w130284 cp ⊢
      exact ⟨fun x => d x.2 + x.1 + 3 ^ (τ (d x.2) * (x.1 * x.1.factorial + x.1 + 1)), by fun_prop, fun _ _ => rfl⟩
    simp only [p]
    generalize w352827 = τ at w130284 ⊢
    exact ⟨fun x => τ x.2 * (P x.1 * (P x.1).factorial + P x.1 + 1), by fun_prop, fun _ _ _ => rfl⟩
  refine ⟨fun x => S ((W (3 ^ (x.1.1 * (1 + Y x) + x.2)) + 1) ^ x.1.1 + 16 * x.1.2) + 3 ^ (x.1.1 * (1 + Y x) + x.2),
    by fun_prop, fun M C h level b m D n hD hm hc he K _ A σ U t u hb hA hK good x => ?_⟩
  specialize y n b D
  dsimp only
  generalize Y ((n, b), D) = Y at y ⊢
  have g₁ : 8 * w807688.dim A ≤ 32 * b := by omega
  have g₄ : 8 * w807688.dim A * 4 ≤ 32 * b := by omega
  obtain ⟨Ω, factor, own, k⟩ := w821443 b n K A σ U t u hb hA hK good x
  obtain ⟨j, w443008, pr⟩ := w974556 factor.1
  refine ⟨Ω, j, factor, ?_, w443008, ?_⟩
  · obtain ⟨M₀, w376869, θ⟩ := h (8 * w807688.dim A)
    obtain ⟨L, _, z, rfl, deg, w739387⟩ := own _ (w401342 b + m) M₀ w376869
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg w739387
    have le : n ≤ w871670 b n := le_add_right le_add_self
    exact (z.w344674 M₀ w376869 (le_add_left deg) (θ.w019347 z (hc _ g₁ _ deg)
      (w739387.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, w376869, θ⟩ := h (8 * w807688.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (w611892 (b := w401342 b + m) M₀ w376869 le_self_add
    (le_add_left (hm _ g₄)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (w443008.v440608.w211260
    (H := 3 ^ (n * (1 + Y) + D)) M₀ w376869 (level _) (le_add_right ?_) fun V ⟨hV, N, hN, w502884⟩ => ?_)).mono le_self_add
  · rw [w015496, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, w739387⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [w502884, ← w370119, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg w739387
  rw [← y] at w739387
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    w741426 (θ.w019347 z (hc _ g₄ _ deg) w739387)⟩

theorem w841282 : ∃ β : ℕ → ℕ, (∀ n, β n ≤ n) ∧ w411605 β ∧ ∀ M C, w528229 M C →
    (∀ g, w586307 g ∣ M g) → ∀ b n, b ≤ n → w863521 M C b ≤ n → b ≤ β n := by
  classical
  obtain ⟨H, hH, h⟩ := w099141
  obtain ⟨G, hG, le⟩ := w015338 (f := fun x => ((List.range (x.1 + 1)).map fun D => H (x, D)).sum)
    (w686899.w980339 (w686899.map (w686899.v377363 (w686899.add .fst (.const 1))) (h := fun x D => H (x, D)) hH)) .id
  refine ⟨fun n => Nat.findGreatest (w317858 · n (G n)) n, fun n => Nat.findGreatest_le n, ⟨G, hG, fun n =>
    Nat.findGreatest_spec (P := (w317858 · n (G n))) n.zero_le fun K _ _ _ _ _ _ o => absurd o finrank_pos.not_ge⟩,
    fun M C θ level b n l p => Nat.le_findGreatest l fun K _ A σ U t u hb hA hK good x => ?_⟩
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have q := fun g (o : g ≤ 32 * b) => ((s o).trans le_add_self).trans p
  obtain ⟨Ω, j, a₁, a₂, a₃, a₄⟩ := h M C θ level b _ _ n rfl (fun _ => s)
    (fun g o d o' => ((s o').trans le_add_self).trans (q g o)) (fun g o => le_self_add.trans (q g o))
      K A σ U t u hb hA hK good x
  have := (w312143 (fun D => H ((n, b), D)) (le_self_add.trans p)).trans (le n b l)
  exact ⟨Ω, j, a₁, a₂.mono this, a₃, a₄.mono this⟩

theorem w184055 : w486315 := by
  intro _ field
  obtain ⟨β, hβ, s, w865349⟩ := w841282
  obtain ⟨H, hH, complete⟩ := s.w336885 hβ
  obtain ⟨R, hR, search⟩ := w152422 field
  have n : Computable fun x : (ℕ × ℕ) × w807688.w340002 × ℕ => x.2.2 := w686899.snd .snd
  have := hH.comp (n.pair (w686899.add (w686899.add n (w686899.v206528 .fst)) (w686899.snd .fst)))
  refine ⟨_, v587365.w474244 (w686899.v377363 (w686899.add (w686899.v206528 .fst) (.const 1)))
    (hR.comp ((w686899.snd .fst).pair (Computable.snd.pair (this.comp .fst)))), fun b E α n _ h₂ =>
      ⟨fun x hx => ?_, fun e C w290733 p deg w739387 A good => ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, m, c, valid, w634773⟩ := (search α n g _).1 x hx
    obtain ⟨A, good, w561058⟩ := w828499 w719430 g k m c _ n h₂ valid
    exact ⟨A, ⟨good.1.trans (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), good.2⟩, w634773 A w561058⟩
  · have l := w865349 _ _ (w796635 w290733) (w429577 e) b (n + b + E) (by omega)
      (le_add_left p)
    obtain ⟨k, m, c, valid, small, w561058⟩ := complete _ n (n + b + E) A h₂ (by omega)
      (deg.trans (min_le_min_right _ l)) w739387 ⟨good.1.trans l, good.2⟩
    obtain ⟨x, hx, w634773⟩ := (search α n _ _).2 k m c valid small
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, w634773 A w561058⟩

end w595962
