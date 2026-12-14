module
public import P.M17621
public import P.M33987
import P.M72526
import P.M07387
import P.M88122
import P.M01722

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w884961 (w : w178017 L) (p : v921748 L) {Γ : Type} [Fintype Γ] [Nonempty Γ] {V Y' : w131897 → Γ}
    (hV : Loc V) (hY : Loc Y') (γ : w328301) (pB w043532 J₀ : w.W.M.F) (β : ℝ≥0) {T τ w399668 w317754 K : ℝ}
    (hτ : v780494 (fun o => w205776 γ V o ≠ Y' o) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log 2 + Real.log (Fintype.card Γ) ≤ T)
    (w513829 : (β : ℝ) * w530770 (w851296 w.W V) J₀ - K ≤ w530770 (w851296 w.W V) (β • pB))
    (w619423 : dist ((w.v485645 p).v885041 (β • pB)) ((w.v485645 p).v885041 (β • w043532)) ≤ w399668)
    (hshift : dist ((w.v485645 p).v885041 (β • (γ • w043532))) ((w.v485645 p).v885041 (β • w043532)) ≤ w317754) :
    (β : ℝ) * w530770 (w851296 w.W V) J₀ - (K + √T * (w399668 + w317754) + 2 * w176568 τ T * (β * w225675 w043532)) ≤
      (w.v485645 p).b (w851296 w.W Y') ((w.v485645 p).v885041 (β • w043532)) := by
  have hm : w357961.v296260 (w.W.M.Sub Unit) = 1 := w322504.w948958.trans w.W.mass
  have w203211 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w850081 : ∀ {Z : w131897 → Γ}, Loc Z → (w851296 w.W Z).v463997 = 0 := fun w512847 => (w.W.w292090 (w437213 w512847)).1
  have w254702 : ∀ {Z : w131897 → Γ}, Loc Z → w225675 (w851296 w.W Z).w219048 ≤ √T := by
    intro Z w512847
    have h1 : w225675 (w851296 w.W Z).w219048 ^ 2 = H Z := by rw [w560912.w643623 hm, w850081 w512847, w761826 w512847]; ring
    have h2 := w883580.w169977.w816298 w512847
    rw [← Real.sqrt_sq (w603083 _)]
    exact Real.sqrt_le_sqrt (by rw [h1]; linarith)
  have hv1 : (w.v485645 p).w907786 ((w.v485645 p).v885041 (β • pB)) = 0 := ((w.v485645 p).w453492 (β • pB) 0).2.1
  have w291978 : (w.v485645 p).w907786 ((w.v485645 p).v885041 (β • w043532)) = 0 := ((w.v485645 p).w453492 (β • w043532) 0).2.1
  have w677075 : (w.v485645 p).w907786 ((w.v485645 p).v885041 (β • (γ • w043532))) = 0 :=
    ((w.v485645 p).w453492 (β • (γ • w043532)) 0).2.1
  have s2 : w530770 (w851296 w.W V) (β • pB) ≤ (w.v485645 p).b (w851296 w.W V) ((w.v485645 p).v885041 (β • pB)) := by
    have h := ((w.v485645 p).w429547 (w851296 w.W V) (β • pB)).1
    rw [w560912.w401340 hm, w850081 hV, zero_mul, sub_zero] at h
    exact h
  have w624511 : (w.v485645 p).b (w851296 w.W V) ((w.v485645 p).v885041 (β • pB)) ≤
      (w.v485645 p).b (w851296 w.W V) ((w.v485645 p).v885041 (β • w043532)) + √T * w399668 := by
    have h := w883580.w169977.w542989 (w.v485645 p) (w851296 w.W V) hv1 w291978
    have h' : w225675 (w851296 w.W V).w219048 * dist ((w.v485645 p).v885041 (β • pB)) ((w.v485645 p).v885041 (β • w043532)) ≤ √T * w399668 :=
      mul_le_mul (w254702 hV) w619423 dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.v485645 p).b (w851296 w.W V) ((w.v485645 p).v885041 (β • pB)) -
      (w.v485645 p).b (w851296 w.W V) ((w.v485645 p).v885041 (β • w043532)))]
  have w886459 : (w.v485645 p).b (w851296 w.W V) ((w.v485645 p).v885041 (β • w043532)) =
      (w.v485645 p).b (w851296 w.W (w205776 γ V)) ((w.v485645 p).v885041 (β • (γ • w043532))) := by
    have e2 : w.W.v481252 γ (w851296 w.W V) = w851296 w.W (w205776 γ V) := by rw [← w058570.v050755]; exact w700113 γ hV
    have w694113 : (w.w167406 p).w640331 γ ((w.v485645 p).v885041 (β • w043532)) = (w.v485645 p).v885041 (β • (γ • w043532)) := by
      rw [← w.tov166225.w275783 p γ, w.W.w527087, ← w058570.v050755]
    rw [← w.tov166225.w115964 p γ (w851296 w.W V), e2, w694113]
  have w407511 : (w.v485645 p).b (w851296 w.W (w205776 γ V)) ((w.v485645 p).v885041 (β • (γ • w043532))) ≤
      (w.v485645 p).b (w851296 w.W (w205776 γ V)) ((w.v485645 p).v885041 (β • w043532)) + √T * w317754 := by
    have h := w883580.w169977.w542989 (w.v485645 p) (w851296 w.W (w205776 γ V)) w677075 w291978
    have h' : w225675 (w851296 w.W (w205776 γ V)).w219048 * dist ((w.v485645 p).v885041 (β • (γ • w043532))) ((w.v485645 p).v885041 (β • w043532)) ≤
        √T * w317754 := mul_le_mul (w254702 (hV.w205776 γ)) hshift dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.v485645 p).b (w851296 w.W (w205776 γ V)) ((w.v485645 p).v885041 (β • (γ • w043532))) -
      (w.v485645 p).b (w851296 w.W (w205776 γ V)) ((w.v485645 p).v885041 (β • w043532)))]
  have w215507 : (w.v485645 p).b (w851296 w.W (w205776 γ V)) ((w.v485645 p).v885041 (β • w043532)) ≤
      (w.v485645 p).b (w851296 w.W Y') ((w.v485645 p).v885041 (β • w043532)) + 2 * w176568 τ T * (β * w225675 w043532) := by
    have h := w883580.w169977.w272206 (w.v485645 p) (w851296 w.W (w205776 γ V)) (w851296 w.W Y') w291978
    have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hd : dist (w851296 w.W (w205776 γ V)).w219048 (w851296 w.W Y').w219048 ≤ 2 * w176568 τ T :=
      le_trans (w560912.w473092 hm _ _) (w545772 w.W (hV.w205776 γ) hY hτ hτ2 (by linarith))
    have ho : dist ((w.v485645 p).v885041 (β • w043532)) v887503.o ≤ β * w225675 w043532 := by
      rw [(w.v485645 p).w128974, w560912.w500733, w903466.w889675]
      have h1 := w560912.w643623 hm w043532
      have h2 : w225675 w043532.w219048 ≤ w225675 w043532 :=
        (sq_le_sq₀ (w603083 _) (w603083 _)).1 (by rw [h1]; nlinarith [sq_nonneg w043532.v463997])
      exact mul_le_mul_of_nonneg_left h2 β.2
    have hf : 0 ≤ 2 * w176568 τ T := by unfold w176568; positivity
    have h' := mul_le_mul hd ho dist_nonneg hf
    linarith [le_abs_self ((w.v485645 p).b (w851296 w.W (w205776 γ V)) ((w.v485645 p).v885041 (β • w043532)) -
      (w.v485645 p).b (w851296 w.W Y') ((w.v485645 p).v885041 (β • w043532)))]
  have hB : 0 ≤ w399668 := le_trans dist_nonneg w619423
  linarith

end w883580.Field.v690086

namespace w883580.Field.w865716
open w357961 w357961.w080701 w903466 w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem w868966 (G : w865716 b c) (w143865 : 0 < G.n) (j : ℕ) :
    w704569 (G.w705506 j) fun o => ((fun k : Fin G.n => G.X k o), G.Z o, G.R o,
      fun i : Fin G.N => (G.w007812 i o, G.w065886 i o)) := by
  intro o o' h
  have hX : ∀ k (hk : k < G.n), G.X k o = G.X k o' := fun k hk =>
    congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  have w512847 : G.Z o = G.Z o' := congrArg (fun p => p.2.1) h
  induction j with
  | zero => simp [w705506, w512847]
  | succ j ih => simp only [w705506, hX (G.n - (j + 1)) (by omega), ih]

theorem w014695 (w : w883580.Field.v690086.w178017 L) (sc : w816080) (g : w566519) (p₀ : v921748 L) {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}
    (G : w865716 (w.v072991 1) w.w809109) (C : v887503 g sc.n G.n τ₀ τ₁ ϑ) {G₀ e₀ ε₀ : ℝ}
    (w611616 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc.ω τ' (G.w990750 k) sc.n (C.S r τ').w321324 G₀ G₀ e₀ sc.τ ε₀)
    (w473444 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc.ω τ' (G.M k) sc.n (C.S r τ').w321324 G₀ G₀ e₀ sc.τ ε₀)
    (w143865 : 0 < G.n) (N₀ : ℕ) [NeZero N₀] {w000307 : ℝ} (gc : ℕ → w328301) (w459300 : ℕ → w131897 → w778835 w.D N₀)
    (w776505 : ∀ j < G.N, v780494 (fun o => w205776 (gc j) (fun o => w909024 (w.v072991 1) N₀ (G.w641148 0 o)) o ≠ w459300 j o) ≤ w000307)
    (w653709 : ∀ j < G.N, Loc (w459300 j))
    {w399668 w317754 κ : ℝ} (hκ : 0 ≤ κ)
    (w619423 : dist ((w.v485645 p₀).v885041 (g.β.toNNReal • (G.w984260 w (fun r τ' => (C.S r τ').w321324) w473444 ⊞₂
        G.w649167 w (fun r τ' => (C.S r τ').w321324) w473444)))
      ((w.v485645 p₀).v885041 (g.β.toNNReal • G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616)) ≤ w399668)
    (hshift : ∀ j < G.N,
      dist ((w.v485645 p₀).v885041 (g.β.toNNReal • (gc j • G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616)))
        ((w.v485645 p₀).v885041 (g.β.toNNReal • G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616)) ≤ w317754)
    (hpos : ∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
      -κ ≤ w530770 (w851296 w.W fun o => w909024 (w.v072991 1) N₀ (G.w641148 0 o))
        ((w473444 (G.n - k) k τ').Y fun o => w909024 (w.v072991 1) (G.M k) (G.w641148 k o)))
    (hT : (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) + Real.log 2 ≤ sc.T)
    (hu : w000307 ≤ 1 / 2) :
    ∀ j < G.N,
      g.β * w530770 (w851296 w.W fun o => w909024 (w.v072991 1) N₀ (G.w641148 0 o))
          (w381257 Finset.univ fun τ' => (w473444 G.n 0 τ').Y fun o => w909024 (w.v072991 1) (G.M 0) (G.w641148 0 o)) -
        (g.β * (G.n * (Fintype.card w.D : ℝ) * κ) + √sc.T * (w399668 + w317754) +
          2 * w176568 w000307 sc.T * g.β *
            w225675 (G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616)) ≤
      (w.v485645 p₀).b (w851296 w.W (w459300 j))
        ((w.v485645 p₀).v885041 (g.β.toNNReal • G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616)) := by
  intro j hj
  have hβ : ((g.β.toNNReal : ℝ≥0) : ℝ) = g.β := Real.coe_toNNReal _ g.w751549.le
  have hloc : Loc (G.w641148 0) := Loc.w966344 G.w405995.1 (G.w868966 w143865 (G.n - 0))
  have hV : Loc (fun o => w909024 (w.v072991 1) N₀ (G.w641148 0 o)) := hloc.comp (w909024 (w.v072991 1) N₀)
  have w852349 : Real.log 2 + Real.log (Fintype.card (w778835 w.D N₀)) ≤ sc.T := by
    have hc : Fintype.card (w778835 w.D N₀) = N₀ ^ Fintype.card w.D := by
      simp [w778835, Fintype.card_fun, ZMod.card]
    rw [hc, Nat.cast_pow, Real.log_pow]
    linarith
  have w779677 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [v166225.w182583 w.tov166225, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L]
  have hcard : ((((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card : ℕ) : ℝ) ≤
      G.n * Fintype.card w.D := by
    rw [Finset.card_product, Finset.card_univ, Nat.cast_mul, w779677]
    have h1 : ((Finset.range G.n \ {0}).card : ℝ) ≤ G.n := by
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  have w513829 : ((g.β.toNNReal : ℝ≥0) : ℝ) * w530770 (w851296 w.W fun o => w909024 (w.v072991 1) N₀ (G.w641148 0 o))
      (w381257 Finset.univ fun τ' => (w473444 G.n 0 τ').Y fun o => w909024 (w.v072991 1) (G.M 0) (G.w641148 0 o)) -
      g.β * (G.n * (Fintype.card w.D : ℝ) * κ) ≤
      w530770 (w851296 w.W fun o => w909024 (w.v072991 1) N₀ (G.w641148 0 o))
        (g.β.toNNReal • (G.w984260 w (fun r τ' => (C.S r τ').w321324) w473444 ⊞₂
          G.w649167 w (fun r τ' => (C.S r τ').w321324) w473444)) := by
    rw [w903466.w659468, hβ]
    have h1 := w828581 (w851296 w.W fun o => w909024 (w.v072991 1) N₀ (G.w641148 0 o))
      (G.w984260 w (fun r τ' => (C.S r τ').w321324) w473444) (G.w649167 w (fun r τ' => (C.S r τ').w321324) w473444)
    have h2 : ∑ w212697 ∈ (Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        w530770 (w851296 w.W fun o => w909024 (w.v072991 1) N₀ (G.w641148 0 o))
          ((w473444 (G.n - w212697.1) w212697.1 w212697.2).Y fun o => w909024 (w.v072991 1) (G.M w212697.1) (G.w641148 w212697.1 o)) ≤
        w530770 (w851296 w.W fun o => w909024 (w.v072991 1) N₀ (G.w641148 0 o)) (G.w649167 w (fun r τ' => (C.S r τ').w321324) w473444) :=
      w667358 _ _ _
    have h3 := Finset.card_nsmul_le_sum ((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
      (fun w212697 => w530770 (w851296 w.W fun o => w909024 (w.v072991 1) N₀ (G.w641148 0 o))
        ((w473444 (G.n - w212697.1) w212697.1 w212697.2).Y fun o => w909024 (w.v072991 1) (G.M w212697.1) (G.w641148 w212697.1 o))) (-κ)
      (fun w212697 hk => by
        obtain ⟨w578897, -⟩ := Finset.mem_product.1 hk
        obtain ⟨w999132, w532320⟩ := Finset.mem_sdiff.1 w578897
        exact hpos w212697.1 (Nat.pos_of_ne_zero (by simpa using w532320)) (Finset.mem_range.1 w999132) w212697.2)
    rw [nsmul_eq_mul] at h3
    have hk : -((G.n : ℝ) * (Fintype.card w.D : ℝ) * κ) ≤
        ((((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card : ℕ) : ℝ) * -κ := by
      nlinarith
    have htop : G.w984260 w (fun r τ' => (C.S r τ').w321324) w473444 =
        w381257 Finset.univ fun τ' => (w473444 G.n 0 τ').Y fun o => w909024 (w.v072991 1) (G.M 0) (G.w641148 0 o) := rfl
    rw [htop] at h1
    have w137697 : w530770 (w851296 w.W fun o => w909024 (w.v072991 1) N₀ (G.w641148 0 o))
        (w381257 Finset.univ fun τ' => (w473444 G.n 0 τ').Y fun o => w909024 (w.v072991 1) (G.M 0) (G.w641148 0 o)) -
        G.n * (Fintype.card w.D : ℝ) * κ ≤
        w530770 (w851296 w.W fun o => w909024 (w.v072991 1) N₀ (G.w641148 0 o))
          ((w381257 Finset.univ fun τ' => (w473444 G.n 0 τ').Y fun o => w909024 (w.v072991 1) (G.M 0) (G.w641148 0 o)) ⊞₂
            G.w649167 w (fun r τ' => (C.S r τ').w321324) w473444) := by
      linarith
    rw [htop]
    have := mul_le_mul_of_nonneg_left w137697 g.w751549.le
    rw [mul_sub] at this
    linarith
  have key := w883580.Field.v690086.w884961 w p₀ hV (w653709 j hj) (gc j)
    (G.w984260 w (fun r τ' => (C.S r τ').w321324) w473444 ⊞₂ G.w649167 w (fun r τ' => (C.S r τ').w321324) w473444)
    (G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616)
    (w381257 Finset.univ fun τ' => (w473444 G.n 0 τ').Y fun o => w909024 (w.v072991 1) (G.M 0) (G.w641148 0 o))
    g.β.toNNReal (w776505 j hj) hu w852349 w513829 w619423 (hshift j hj)
  rw [hβ] at key
  linarith

end w883580.Field.w865716
