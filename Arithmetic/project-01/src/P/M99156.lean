import P.M41489
import P.M73808
import P.M72368
import P.M72279
set_option autoImplicit false

namespace w858682.w200878
end w858682.w200878
namespace w438756.w200878
open w858682 w858682.w200878
variable [v139598]
open MvPolynomial Matrix w955610 E291425 w740347 w740347.v879065 w456828 Submodule
open Fintype (card)
attribute [local irreducible] w456828.w731930
theorem v337716 {ι κ Q L : Type} [Field Q] [Field L] [Algebra Q L] (w : ι → L) (y : κ → Q) :
    (aeval w : MvPolynomial ι Q →ₐ[Q] L) ∘ C ∘ y = algebraMap Q L ∘ y := _root_.funext fun _ => aeval_C _ _

theorem v201174 {e δ t j : ℕ} (he : e ≤ j) (hd : δ ≤ j) (ht : t ≤ T 6 j) : e + 1 + (0 : Fin 2) + (e + 1 + (1 : Fin 2)) +
    δ * (e + 1 + (1 : Fin 2)) + (t + δ) * (e + 1 + (1 : Fin 2)) ≤ T 10 j := by
  have r : ∀ i a, a ≤ j + 2 → Le i (T 6 j) a := fun i a h => .v570375 (h.trans ((Nat.add_le_add_left (by omega) j).trans (w765902 6 _)))
  rw [Fin.val_zero, Fin.val_one]
  have a := r 0 (e + 1 + 1) (by omega)
  have b := r 0 δ (by omega)
  exact w560616 3 6 ((((r 0 (e + 1 + 0) (by omega)).add a).add (b.mul a)).add (((Le.v570375 (j := 0) ht).add b).mul (a.mono (k := 1))))
theorem w130284 {ι : Type} [Fintype ι] [DecidableEq ι] {t j : ℕ} (n1 : card ι ≤ T 14 j) (ht : t ≤ T 14 j) :
    card (ι × (Fin t → ι)) + card (ι × ι × (Fin t → ι)) * T 20 (T 14 j) + 2 ≤ T 40 j := by
  have r : Le 3 (T 14 j) (card (ι × (Fin t → ι))) := .v558824 (Fintype.card_prod _ _).le ((Le.v570375 n1).mul
    (.v558824 (w364621 n1 ht (lt_of_lt_of_le (by norm_num) (w896229 14 j))) ((Le.v570375 (j := 0) le_rfl).pow (.v570375 le_rfl))))
  exact w560616 24 14 (Le.add (r.mono.add ((Le.v558824 (Fintype.card_prod _ _).le ((Le.v570375 n1).mul r)).mono.mul ((Le.v570375 (j := 0) le_rfl).T 20))) Le.v952775)

set_option maxHeartbeats 800000 in
theorem v676901 (w234448 : w842685) : w793860 := fun M κ δ D k G ok j ε w766485 w191678 w382937 ⟨A, B, Y, le, w234395, w187344, w807418, hY⟩ => by
  have e1 := v139598.one.trans w191678
  obtain ⟨t, ht, G', hG⟩ := w234448 M κ δ D k G ok
  have two := D.two
  have w265582 := ok.le
  obtain ⟨L, _, _, x, φ, hx, top, hφ⟩ := w917188 D.prime (F := D.F) fun P =>
    ⟨v879065.v202846 D.prime D.hom D.w169362 (by omega) D.maps D.nd, D.maps P⟩
  obtain ⟨τ, t0, hτ⟩ : ∃ τ : (w387038 M w687479 ⧸ D.I) →ₗ[w687479] L, LinearMap.ker τ = ⊥ ∧ ∀ P, τ (Ideal.Quotient.mk D.I P) = aeval x P :=
    ⟨(Ideal.Quotient.liftₐ D.I (aeval x) fun P => (hx P).2).toLinearMap, LinearMap.ker_eq_bot'.2 fun a z => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hx P).1 z), fun _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ∀ a, Fin (A.r a) → w387038 M w687479, ∀ a i, Ψ a i = w075181 (B a i) (A.P a) := ⟨_, fun _ _ => rfl⟩
  have hom : ∀ a i, (Ψ a i).IsHomogeneous (A.e + 1 + a) := fun a i => hΨ a i ▸ w896880 _ (A.hom a)
  have c : ∀ a, LinearIndependent w687479 (aeval x ∘ Ψ a) ∧
      span w687479 (Set.range (aeval x ∘ Ψ a)) = span w687479 (Set.range fun i => aeval x (A.P a i)) := fun a => by
    have := (A.ind a).map' τ t0
    simp only [Function.comp_def, hτ, hΨ, w736598] at this ⊢
    exact w683317 (w187344 a) this
  have hm : span w687479 (Set.range (aeval x ∘ Ψ 1)) = v780494 w687479 x (aeval x ∘ Ψ 0) := by
    have := congrArg (Submodule.map τ) A.mul
    simp only [map_span, ← Set.range_comp, Function.comp_def, hτ] at this
    simp only [map_mul, aeval_X] at this
    rw [w005883, (c 0).2, (c 1).2, ← w005883, this]
  have h0 := (c 0).1.ne_zero ⟨0, A.ne⟩
  have w899098 : LinearIndependent w687479 x := Fintype.linearIndependent_iff.2 fun v z i => by
    have := congrArg (eval (Pi.single i 1)) (w382937.1 (w075181 v X) ((hx _).1 (by simpa only [w736598, aeval_X] using z))
      (w896880 _ (isHomogeneous_X w687479)))
    simpa [w592333] using this
  have w322294 : ∀ i, φ (x i) = aeval x (D.F i) := fun i => by simpa using hφ (X i)
  choose f hf using fun i => w250028 (D.w169362 i) x
  choose g' hg' using fun i l => w250028 ((hG i).2 l) x
  simp only [← w322294] at hf
  have w783540 : ∀ (y : w265173 (Fin (M + 1)) (Fin (A.r 0)) (Fin (A.r 1)) δ t → w687479) k,
      E ⟨0, A.ne⟩ (algebraMap w687479 L ∘ y) (aeval x ∘ Ψ 0) (aeval x ∘ Ψ 1) (φ ∘ aeval x ∘ Ψ 1) k = 0 ↔ ∀ z : Y,
        E ⟨0, A.ne⟩ y (aeval z.1 ∘ Ψ 0) (aeval z.1 ∘ Ψ 1) (aeval (v987712 D.F z.1) ∘ Ψ 1) k = 0 := fun y k => by
    obtain ⟨e, l, h⟩ := w907750 ⟨0, A.ne⟩ y (hom 0) (hom 1) (q' := bind₁ D.F ∘ Ψ 1) (fun i => (hom 1 i).aeval _ D.w169362) k
    have a : ∀ z : w480226 M, E ⟨0, A.ne⟩ y (aeval z ∘ Ψ 0) (aeval z ∘ Ψ 1) (aeval (v987712 D.F z) ∘ Ψ 1) k =
        aeval z (E ⟨0, A.ne⟩ (C ∘ y) (Ψ 0) (Ψ 1) (bind₁ D.F ∘ Ψ 1) k) := fun z => by
      rw [w800006, v337716]
      congr 1
      exact _root_.funext fun i => (aeval_bind₁ _ _ _).symm
    rw [show φ ∘ aeval x ∘ Ψ 1 = aeval x ∘ bind₁ D.F ∘ Ψ 1 from _root_.funext fun i => hφ _, ← v337716 x, ← w800006, hx]
    refine ⟨fun m z => (a z).trans ((hY z z.2).1 m), fun m => by_contra fun n => ?_⟩
    obtain ⟨z, w617143, w020316⟩ := w807418 _ ⟨n, e, l.trans (v201174 (by omega) (by omega) (w161764 ht)), h⟩
    exact w020316 ((a z).symm.trans (m ⟨z, w617143⟩))
  obtain ⟨y₀, a0, a1⟩ := ex φ h0 (c 1).1 w899098 hm hf (G := g') fun i => by
    simpa only [map_sub, map_pow, map_sum, map_mul, aeval_X, sub_eq_zero, hg', w322294] using (hx _).2 (hG i).1
  have hh : ∀ (z : Y) a, ∀ w ∈ ({z.1, v987712 D.F z.1} : Set (w480226 M)), v818239 (aeval w ∘ Ψ a) ≤ ε := fun z a w m =>
    (congrArg v818239 (_root_.funext fun i => (congrArg (eval w) (hΨ a i)).trans (w916265 _ _ _))).trans_le ((hY z z.2).2 a w m)
  have n0 : 0 < T 14 j := lt_of_lt_of_le (by norm_num) (w896229 14 j)
  have n1 : card (Fin (M + 1)) ≤ T 14 j := (Fintype.card_fin _).trans_le (w718892 14)
  obtain ⟨y, w277002, w747348, w583709⟩ := w750059 (σ := Y) ⟨0, A.ne⟩ n1 ((Fintype.card_fin _).trans_le (w718892 14)) ((Fintype.card_fin _).trans_le (w718892 14))
    (w718892 14) (w161764 ht) ((Fintype.card_coe Y).trans_le w234395) n0 e1 (fun z => hh z 0 _ (.inl rfl)) (fun z => hh z 1 _ (.inl rfl))
    (fun z => hh z 1 _ (.inr rfl)) a0 fun z k => (w783540 y₀ k).1 (a1 k) z
  obtain ⟨g, s, u, w586492, s0, hu⟩ := v537254 φ h0 (c 1).1 hm hf (fun V => w382937.2 L x φ V (Ideal.ext hx) top (_root_.funext w322294)) w277002
    fun k => (w783540 y k).2 fun z => w747348 z k
  have U : aeval x ∘ (fun i => w075181 (g i) X) = u := _root_.funext fun i => by
    simpa only [Function.comp_apply, w736598, aeval_X] using (hu i).1
  have U' : ∀ z : w480226 M, aeval z ∘ (fun i => w075181 (g i) X) = g *ᵥ z := fun z => _root_.funext fun i => w592333 _ _
  have key : ∀ z : w480226 M, D.I ≤ w001567 w687479 z → δ * v818239 (g *ᵥ z) + 2 * v139598.ω ≤ (T 40 j : ℕ) * ε + v818239 (g *ᵥ v987712 D.F z) := fun z hz => by
    have tr : ∀ P P' : w387038 M w687479, aeval x P = aeval x P' → aeval z P = aeval z P' := fun P P' h =>
      sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hz ((hx _).1 ((map_sub _ _ _).trans (sub_eq_zero.2 h)))))
    have w456038 : g *ᵥ v987712 D.F z = s • w511031 y (g *ᵥ z) := _root_.funext fun i => by
      have := tr (bind₁ D.F (w075181 (g i) X)) (C s * w511031 (C ∘ y) (fun i => w075181 (g i) X) i) (by
        rw [← hφ, map_mul, w483438, v337716, U, aeval_C, ← (hu i).2.1, ← U]; rfl)
      rw [aeval_bind₁, map_mul, w483438, v337716, U', aeval_C] at this
      exact (congrFun (U' _) i).symm.trans this
    have w475049 := v791119 w583709 (u := g *ᵥ z) (v := w511031 y (g *ᵥ z)) fun i => by
      have := tr (w075181 (g i) X ^ (t + δ)) (∑ l, v387176 (C ∘ y) (fun i => w075181 (g i) X) i l * w511031 (C ∘ y) (fun i => w075181 (g i) X) l) (by
        simp only [map_pow, map_sum, map_mul, w483438, w849198, v337716, U]
        exact (congrArg (· ^ (t + δ)) (congrFun U i)).trans (hu i).2.2)
      simp only [map_pow, map_sum, map_mul, w483438, w849198, v337716, U'] at this
      exact (congrArg (· ^ (t + δ)) (congrFun (U' z) i)).symm.trans this
    have w303567 := w130284 n1 (w161764 ht)
    have w824431 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 w303567) (zero_le_one.trans e1)
    have w629055 := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (card (Fin (M + 1) × (Fin t → Fin (M + 1))))) e1
    rw [w456038, w148100 _ s0]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, add_mul, add_mul, mul_assoc, Nat.cast_ofNat] at w824431
    linarith
  obtain ⟨C, hC⟩ := w858682.G.w974735 (fun i => w075181 (g i) X) fun i => w896880 _ (isHomogeneous_X w687479)
  refine ⟨g, w586492, fun z ⟨_, hz, _, sl⟩ => ?_⟩
  obtain ⟨n, h | h⟩ := sl.w059429 two (fun v => v818239 (g *ᵥ v)) fun v => (congrArg v818239 (U' v)).ge.trans (hC v)
  · exact h.trans (mul_le_mul (Nat.ofNat_le_cast.2 (le_trans (by norm_num) (w896229 40 j))) w191678 (zero_le_one.trans v139598.one) (Nat.cast_nonneg _))
  refine le_of_add_le_add_right (h.trans (key _ ?_))
  clear h
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun P h => (aeval_bind₁ _ _ _).symm.trans (ih (D.maps P h))

end w438756.w200878
