import P.M33989
import P.M84276
import P.M15349
set_option autoImplicit false

namespace w258468.w416438.W
open IntermediateField Set w803620 w575609
open w258468.W (w197049 w488775)
open w955610 (Over w874281)
open Fintype (card)
open w740347.w196953.J (w707046)

theorem w058800 (w059429 : w258468.W.w943397) (w840570 : w803620.w931621) (w102785 : w803620.w866873) (fix : w258468.W.w719271) (s e B C : ℕ)
    (tb : (fun s B : ℕ => w159674 fun k K σ _ _ _ _ _ => IsAlgClosed k → Uncountable k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → v667774 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ w803620.v657442 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, w544874 k x σ O b → O.valuation φ * w874281 O (U j) ^ J ≤ w874281 O (U i) ^ J * ht x O ^ g) (B + s) C)
    (w868153 : (fun s e : ℕ => w258468.W.w944105 s fun k K σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, w197049 k x O b J → w369767 O π → w915440 D (l * (2 * s + 1)) O π ∨
  ∃ r ≤ e * (2 * s + 1), ((w351783 k O fun a => x (J a) / x b) → r = 0) ∧ ∃ g, w161820 D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ r * x b ^ (s + 4 * card σ * e) * w707046 D u ^ (m + 2 * e)) ≤ O.valuation g) s e)
    (emb : (fun s B : ℕ => w258468.W.w944105 s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, w803620.v657442 k U = w296947 D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ w803620.v657442 k x ^ B) (s + 4 * s * e) B)
    {N : ℕ} (hN : N = s ^ s * (s * (s * (e * (2 * s + 1))))) : w258468.W.w944105 s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ 2 ^ N * C + 1 + 2 * e := by
  intro k K _ _ _ _ fg σ _ _ z D w357546 cl w916319 ne M hM x l u x1 top w942729 rel w170323 w733006
  have w656176 := w868153 k K fg σ z D w357546 cl w916319 ne M hM x l u x1 top w942729 rel w170323 w733006
  have fx := fix s k K fg σ z D w357546 cl w916319 ne M hM x l u x1 top w942729 rel w170323 w733006
  beta_reduce at w656176 fx ⊢
  have w131407 := (w972962 w357546.tb top).trans hM
  have r' : ∀ t, s ≤ t → v667774 k t x := fun t h n a y b c => (rel n a y b c).imp fun A q => ⟨q.1, q.2.1.trans h, q.2.2⟩
  have n' : ∀ t, s ≤ t → w403459 D t x := fun t h m a => (w733006 m a).imp fun g q => ⟨q.1, fun O o => (q.2 O o).mono (pow_le_pow_right' (w017923 x O) h)⟩
  have em := emb k K fg σ z D w357546 cl w916319 ne M (hM.trans le_self_add) x l u x1 top w942729 (r' _ le_self_add)
    ⟨w170323.1, w170323.2.1, w170323.2.2.1, fun b h => (w170323.2.2.2 b h).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b le_self_add) _)⟩ (n' _ le_self_add)
  beta_reduce at em
  have t := tb k K fg σ cl w916319 M (hM.trans le_add_self) x x1 top (r' _ le_add_self)
  by_contra! lt
  obtain ⟨a₀, e1⟩ := id x1
  choose ψ w155750 U hU hψ using fun i : Fin (2 ^ N * C + 1) => em (i + 1 + 2 * e) (by omega) (s + 4 * card σ * e) (by gcongr)
  have : Nonempty (ValuationSubring K) := ⟨⊤⟩
  choose E hE using fun (J : σ → Fin M) i => v676901 (w059429 k K fg σ z D w357546 _ x top s (x ∘ J) i x1 rel (range_comp_subset_range J x)).1
  obtain ⟨f, hf⟩ := w546767 (N := N) C (κ := (σ → Fin M) × σ × Fin s × Fin (e * (2 * s + 1))) (by
    have := a₀.pos
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hN]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left hM _).trans (Nat.pow_le_pow_right (by omega) w131407)) (Nat.mul_le_mul_right _ w131407))
    fun i q => w856118 D x (s + 4 * card σ * e) (i + 1 + 2 * e) (ψ i) (Fin.append (fun a => ψ i * U i a) (0 : Fin s → K)) (E q.1 q.2.1 q.2.2.1) q.2.2.2
  have hV : ∀ i, Fin.append (fun a => ψ i * U i a) (0 : Fin s → K) ≠ 0 ∧ ∀ a, Fin.append (fun a => ψ i * U i a) (0 : Fin s → K) a ∈ w803620.v657442 k x ^ (B + s) := fun i => ⟨fun q => by
    obtain ⟨g, w586492, hg⟩ := n' (s + 4 * card σ * e) le_self_add (i + 1 + 2 * e) (by omega)
    refine w586492 ((Submodule.span_le (p := ⊥)).2 (range_subset_iff.2 fun a => ?_) ((hU i).ge (w106561.2 hg)))
    exact (mul_eq_zero.1 ((Fin.append_left (fun a => ψ i * U i a) (0 : Fin s → K) a).symm.trans (congrFun q _))).resolve_left (w155750 i), fun a => by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · beta_reduce
      rw [Fin.append_left]
      exact w857491 x1 B s (hψ i a)
    · beta_reduce
      rw [Fin.append_right]
      exact zero_mem _⟩
  obtain ⟨i, j, w842588, g, hg⟩ := t (fun i => Fin.append (fun a => ψ (f i) * U (f i) a) 0) fun i => hV (f i)
  replace hf := hf i j
  replace w842588 := f.strictMono w842588
  beta_reduce at hf hg
  generalize f i = i, f j = j at hf w842588 hg
  obtain ⟨φ, w425015, hφ⟩ := hg (l * (g + 1))
  obtain ⟨δ, hδ⟩ : ∃ δ, (j : ℕ) + 1 + 2 * e = i + 1 + 2 * e + (δ + 1) := ⟨j - i - 1, by omega⟩
  have al : ∀ a, IsAlgebraic k (φ * (ψ j / ψ i) ^ (l * (g + 1)) * u ^ ((δ + 1) * (g + 1)) * x a) := fun a => fx (2 * s + 1) _ fun O b J π go un => by
    refine (w656176 (j + 1) j.1.succ_pos (by omega) O b J π go un).imp_right fun ⟨r, rR, w575353, g', g1, g2⟩ => ?_
    obtain ⟨pd, go⟩ := go
    have h := hφ O b pd
    obtain ⟨w277002, w221899, t, o, d, -⟩ := pd
    obtain ⟨w726233, -, -, up, -⟩ := w102785 k K fg σ O t o d
    have a' := fun m g γ => (w840570 k K fg σ z D w357546 O w726233).2.1 _ o m g γ (up π un) (by rwa [Function.update_self])
    have w370381 := (w102785 k K fg σ O _ o (up π un)).2.1
    generalize Function.update t o π = v at a' w370381
    have hx : ∀ a, O.valuation (x a) ≤ O.valuation (x b) := fun a => (O.valuation_le_iff _ _).2 ⟨⟨_, w221899 a⟩, div_mul_cancel₀ _ w277002⟩
    have X : ht x O = O.valuation (x b) := le_antisymm (w161048 (by simpa only [e1, map_one] using hx a₀) hx) (w647261 x O b)
    have hu := (a' _ _ _).1 (w170323.2.2.1 O w726233)
    beta_reduce at hu
    have w579066 : w707046 D v ≠ 0 := fun q => by
      rw [q, map_zero, zero_pow w170323.1.ne', mul_zero] at hu
      exact w170323.2.1 ((Valuation.zero_iff _).1 (le_zero_iff.1 hu))
    obtain ⟨ρ, lo, hi⟩ := v224196 (c := s + 4 * card σ * e) (m := i + 1 + 2 * e) (m' := j + 1 + 2 * e) (p := ψ i) (p' := ψ j) (U := Fin.append (fun a => ψ i * U i a) (0 : Fin s → K))
      (U' := Fin.append (fun a => ψ j * U j a) (0 : Fin s → K)) un w370381
      (fun w q => by simpa only [one_mul, pow_one] using (a' 1 (w707046 D w) 1).1 ⟨w, q, by rw [one_mul, pow_one]⟩) X (Finset.sup_le fun a _ => by
        refine Fin.addCases (fun a => ?_) (fun a => ?_) a
        · have := (a' _ _ _).1 (w106561.1 ((hU i).le (Submodule.subset_span (mem_range_self a))) O w726233)
          beta_reduce at this ⊢
          rw [Fin.append_left, map_mul, map_mul, map_mul, map_pow, map_pow, ← X]
          exact mul_le_mul' le_rfl this
        · beta_reduce
          rw [Fin.append_right, Pi.zero_apply, map_zero]
          exact zero_le) r
      ⟨π, un, fun w q => le_trans (by
        have := mul_le_mul' (le_refl (O.valuation (ψ j))) (g2 w q)
        simpa only [X, map_mul, map_pow, mul_assoc] using this) (w395834 (p := ψ j) (U := U j) w726233.2
          (fun a => (congrArg _ (Fin.append_left (fun a => ψ j * U j a) (0 : Fin s → K) a).symm).trans_le (w975473 O _ _)) ((hU j).ge (w106561.2 g1)))⟩ fun ρ p => by
      rcases go with w160708 | ⟨sub, o', w396367⟩
      · exact absurd (p.trans_eq (w575353 w160708)) ρ.not_lt_zero
      · choose J' w513829 using fun a => sub (mem_range_self a)
        obtain ⟨n, q⟩ := hE J' o' (show w220459 k O (x ∘ J') o' from (funext w513829 : x ∘ J' = _) ▸ w396367)
        have := congrFun hf (J', o', n, ⟨ρ, p.trans_le rR⟩)
        dsimp only at this
        rw [q] at this
        exact this.mp
    rw [X] at h hu
    rw [hδ] at lo
    rw [← mul_div_mul_right (ψ j) (ψ i) (pow_ne_zero ρ un.1)]
    exact v754230 w277002 w579066 (mul_ne_zero (w155750 i) (pow_ne_zero ρ un.1)) (by rw [← e1]; exact w221899 a₀) (w221899 a) h lo hi hu
  have h0 := mul_ne_zero (mul_ne_zero w425015 (pow_ne_zero (l * (g + 1)) (div_ne_zero (w155750 j) (w155750 i)))) (pow_ne_zero ((δ + 1) * (g + 1)) w170323.2.1)
  exact w357546.tb.1.transcendental ne.some (v784864 top x1 h0 al _)

theorem v537254 (tb : w258468.W.w442759) (w868153 : w258468.W.w009565) (emb : w258468.W.w303248) (fix : w258468.W.w719271) (w059429 : w258468.W.w943397) (w840570 : w803620.w931621) (w102785 : w803620.w866873) : w258468.W.w811879 := by
  obtain ⟨w908345, w485854, tb⟩ := tb
  obtain ⟨cG, w076372, w868153⟩ := w868153
  obtain ⟨w879939, pE, emb⟩ := emb
  refine ⟨_, fun s => ?_, fun s => w058800 w059429 w840570 w102785 fix s _ _ _ (tb _) (w868153 s) (emb _) rfl⟩
  have e : w488775 7 10000 s (cG s) := w488775.mono (w076372 s)
  have a : w488775 7 10010 s (s + 4 * s * cG s) := .add .v570375 (.mul (.mul .v952775 .v570375) e.mono)
  have b : w488775 7 20020 s (w879939 (s + 4 * s * cG s) + s) := .add (w488775.v987712 (pE _) a).mono .v570375
  have c : w488775 7 100020020 s (w908345 (w879939 (s + 4 * s * cG s) + s)) := (w488775.v987712 (w485854 _) b).mono
  have n : w488775 7 10010 s (2 ^ (s ^ s * (s * (s * (cG s * (2 * s + 1)))))) :=
    .pow .v952775 (.mul (.pow .v570375 .v570375) (.mul .v570375 (.mul .v570375 (.mul e.mono (.v639272 (.mul .v952775 .v570375))))))
  exact w488775.mono (j := 100020030) (.add (.v639272 (.mul n.mono c.mono)) (.mul .v952775 e.mono))

end w258468.w416438.W
