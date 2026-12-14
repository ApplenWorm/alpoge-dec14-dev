import P.M55354
import P.M84276
set_option autoImplicit false

namespace w258468.w575609
open IntermediateField Set w803620
open w955610 (Over w874281)
open Fintype (card)
open w740347.w196953.J (w707046)

theorem w058800 (w606828 : w258468.w334258) (w170514 : w258468.w786402) (w102785 : w803620.w866873) (fix : w258468.w719271) (s e B C : ℕ)
    (tb : (fun s B : ℕ => w159674 fun k K σ _ _ _ _ _ => IsAlgClosed k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → v667774 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ w803620.v657442 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, w544874 k x σ O b → O.valuation φ * w874281 O (U j) ^ J ≤ w874281 O (U i) ^ J * ht x O ^ g) (B + s) C)
    (w868153 : (fun s e : ℕ => w944105 s fun k _ σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, w544874 k x σ O b → (w351783 k O fun a => x (J a) / x b) → w369767 O π → w915440 D (l * (2 * s + 1)) O π ∨
  ∃ g, w161820 D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧ O.valuation (x b ^ (s + 4 * card σ * e) * (w707046 D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g) s e)
    (emb : (fun s B : ℕ => w944105 s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, w803620.v657442 k U = w296947 D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ w803620.v657442 k x ^ B) (s + 4 * s * e) B) :
    w944105 s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ C + 1 + 2 * e := by
  intro k K _ _ _ _ fg σ _ _ z D w357546 cl ne M hM x l u x1 top w942729 rel w170323 w733006
  have w656176 := w868153 k K fg σ z D w357546 cl ne M hM x l u x1 top w942729 rel w170323 w733006
  have fx := fix s k K fg σ z D w357546 cl ne M hM x l u x1 top w942729 rel w170323 w733006
  beta_reduce at w656176 fx ⊢
  have w131407 := (w972962 w357546.tb top).trans hM
  have r' : ∀ t, s ≤ t → v667774 k t x := fun t h n a y b c => (rel n a y b c).imp fun A q => ⟨q.1, q.2.1.trans h, q.2.2⟩
  have n' : ∀ t, s ≤ t → w403459 D t x := fun t h m a => (w733006 m a).imp fun g q => ⟨q.1, fun O o => (q.2 O o).mono (pow_le_pow_right' (w017923 x O) h)⟩
  have em := emb k K fg σ z D w357546 cl ne M (hM.trans le_self_add) x l u x1 top w942729 (r' _ le_self_add)
    ⟨w170323.1, w170323.2.1, w170323.2.2.1, fun b h => (w170323.2.2.2 b h).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b le_self_add) _)⟩ (n' _ le_self_add)
  beta_reduce at em
  have t := tb k K fg σ cl M (hM.trans le_add_self) x x1 top (r' _ le_add_self)
  by_contra! lt
  choose ψ w155750 U hU hψ using fun i : Fin (C + 1) => em (i + 1 + 2 * e) (by omega) (s + 4 * card σ * e) (by gcongr)
  obtain ⟨i, j, w842588, g, hg⟩ := t (fun i => Fin.append (fun a => ψ i * U i a) 0) fun i => ⟨fun q => by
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
  obtain ⟨φ, w425015, hφ⟩ := hg (l * (g + 1))
  obtain ⟨δ, hδ⟩ : ∃ δ, (j : ℕ) + 1 + 2 * e = i + 1 + 2 * e + (δ + 1) := ⟨j - i - 1, by omega⟩
  obtain ⟨a₀, e1⟩ := id x1
  have al : ∀ a, IsAlgebraic k (φ * (ψ j / ψ i) ^ (l * (g + 1)) * u ^ ((δ + 1) * (g + 1)) * x a) := fun a => fx (2 * s + 1) _ fun O b π pd un => by
    obtain ⟨J, w160708⟩ := (w606828 k K fg σ z D w357546 _ x top cl x1 w942729).1 O b pd
    refine (w656176 (j + 1) j.1.succ_pos (by omega) O b J π pd w160708 un).imp_right fun ⟨g', g1, g2⟩ => ?_
    have h := hφ O b pd
    obtain ⟨w277002, w221899, t, o, d, -⟩ := pd
    have w726233 := (w102785 k K fg σ O t o d).1
    obtain ⟨w579066, a', -⟩ := w170514 k K fg σ z D w357546 O _ w726233.2 w160708
    have hx : ∀ a, O.valuation (x a) ≤ O.valuation (x b) := fun a => (O.valuation_le_iff _ _).2 ⟨⟨_, w221899 a⟩, div_mul_cancel₀ _ w277002⟩
    have X : ht x O = O.valuation (x b) := le_antisymm (w161048 (by simpa only [e1, map_one] using hx a₀) hx) (w647261 x O b)
    have hu := (a' _ _ _).1 (w170323.2.2.1 O w726233)
    beta_reduce at hu
    rw [X] at h hu
    rw [hδ] at g2
    refine v754230 (c := s + 4 * card σ * e) (m := i + 1 + 2 * e) w277002 w579066 (w155750 i) (by rw [← e1]; exact w221899 a₀) (w221899 a) h (le_trans (by rw [map_mul, map_mul _ (ψ j)]; exact mul_le_mul' le_rfl g2)
      (w395834 (p := ψ j) (U := U j) w726233.2 (fun a => ?_) ((hU j).ge (w106561.2 g1)))) (Finset.sup_le fun a _ => ?_) hu
    · exact (congrArg _ (Fin.append_left (fun a => ψ j * U j a) (0 : Fin s → K) a).symm).trans_le (w975473 O _ _)
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · have := (a' _ _ _).1 (w106561.1 ((hU i).le (Submodule.subset_span (mem_range_self a))) O w726233)
        beta_reduce at this ⊢
        rw [Fin.append_left, map_mul, map_mul, map_mul, map_pow, map_pow, ← X]
        exact mul_le_mul' le_rfl this
      · beta_reduce
        rw [Fin.append_right, Pi.zero_apply, map_zero]
        exact zero_le
  have h0 := mul_ne_zero (mul_ne_zero w425015 (pow_ne_zero (l * (g + 1)) (div_ne_zero (w155750 j) (w155750 i)))) (pow_ne_zero ((δ + 1) * (g + 1)) w170323.2.1)
  exact w357546.tb.1.transcendental ne.some (v784864 top x1 h0 al _)

theorem v537254 (w606828 : w258468.w334258) (w170514 : w258468.w786402) (w102785 : w803620.w866873) (w292559 : w341306.w618655.w087046) : w258468.w170018 := by
  rintro ⟨w908345, w485854, tb⟩ ⟨cG, w076372, w868153⟩ ⟨w879939, pE, emb⟩ fix
  have ad := fun f g a b => ((w292559 f g).2 a b).1
  have mu := fun f g a b => ((w292559 f g).2 a b).2.1
  have i0 : Computable fun s : ℕ => s := Computable.id
  exact ⟨_, ad _ _ (ad _ _ (w485854.comp (ad _ _ (pE.comp (ad _ _ i0 (mu _ _ (mu _ _ (.const 4) i0) w076372))) i0)) (.const 1)) (mu _ _ (.const 2) w076372), 
    fun s => w058800 w606828 w170514 w102785 fix s _ _ _ (tb _) (w868153 s) (emb _)⟩

end w258468.w575609
