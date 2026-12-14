import P.M55354
import P.M88464
import P.M28560
import P.M12038
set_option autoImplicit false

noncomputable section
namespace w258468.w042239
open IntermediateField GT w740347.w196953.J Set Module w803620 w803620.w110002
open Fintype (card)
open w848704 (w687479)
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n l : ℕ}
theorem w761499 (h : v080436 k K l) (e : Algebra.trdeg k K = n) : ∃ (z : Fin n → K) (D : Fin n → Derivation k K K), w387038 z D ∧ ∃ u ≠ 0, w161820 D l (fun O => (ht z O)⁻¹) u := by
  obtain ⟨σ, _, _, z, D, f, u, u0, hu⟩ := h
  have hc : card σ = n := by
    have := f.tb.cardinalMk_eq_trdeg
    rw [e, Cardinal.mk_fintype] at this
    exact_mod_cast this
  obtain ⟨ε⟩ : Nonempty (Fin n ≃ σ) := ⟨(Fintype.equivFinOfCardEq hc).symm⟩
  refine ⟨z ∘ ε, D ∘ ε, w451569.w252179 f ε, u, u0, fun O o => ?_⟩
  obtain ⟨w, w247127, w187560⟩ := (hu O o).mono (inv_anti₀ (w414510 (z ∘ ε) O) (w942054 (range_comp_subset_range ε z)))
  exact ⟨w ∘ ε, fun i => w247127 _, by rwa [w451569.w917347]⟩
theorem w236851 {ι : Type} [Fintype ι] {D : Fin n → Derivation k K K} {x : ι → K} {c : K} (a : c ∈ w392597 D l) (b : ∀ i, c * x i ∈ w392597 D l) : w161820 D l (fun O => (ht x O)⁻¹) c := fun O o => by
  obtain ⟨β, m, w564077, e⟩ := w549013 x O
  have h : c * β ∈ w392597 D l := by
    rcases m with rfl | ⟨i, rfl⟩
    · rwa [mul_one]
    · exact b i
  have := (w106561.1 h O o).smul (g' := β⁻¹) (γ' := (ht x O)⁻¹) (by rw [mul_one, map_inv₀, e])
  rwa [mul_comm c, inv_mul_cancel_left₀ w564077] at this
theorem w763651 (w448229 : w803620.w157879) [CharZero k] [Algebra w687479 k] (q : v021549 w687479 k) (w702372 : 0 < l) (h : v080436 k K l) (e : Algebra.trdeg k K = n) : ∃ (x : Fin (n + 1) → K) (D : Fin n → Derivation k K K) (c : K) (L : ℕ),
    w387038 (x ∘ Fin.succ) D ∧ adjoin k (range x) = ⊤ ∧ c ≠ 0 ∧ c ∈ w392597 D L ∧ (∀ i, c * x i ∈ w392597 D L) ∧ l ≤ L ∧ L ≤ (n + 3) * l := by
  obtain ⟨z, D, f, u, u0, hu⟩ := w761499 h e
  have := f.fin
  obtain ⟨r, hr, s, hs, s0, top⟩ := v418731 _ (w448229 k K f.fg _ z D f q l u u0 hu)
  rw [Fintype.card_fin] at hr hs
  have a : u ∈ w392597 D l := w106561.2 fun O o => (hu O o).mono (inv_le_one_of_one_le₀ (w017923 _ _))
  have b : ∀ i, z i * u ∈ w392597 D l := fun i => w106561.2 fun O o => (hu O o).smul (mul_inv_le_one_of_le₀ (w647261 _ _ i) (w414510 _ _).le)
  refine ⟨Fin.cons (r / s) z, D, u * s, _, f, ?_, mul_ne_zero u0 s0, w053351 a hs, fun i => ?_, Nat.le_add_right _ _, by nlinarith⟩
  · rw [Fin.range_cons, ← union_singleton, ← adjoin_adjoin_left, top]
    rfl
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, mul_assoc u, mul_div_cancel₀ _ s0]
      exact w053351 a hr
    · rw [Fin.cons_succ, mul_comm (u * s), ← mul_assoc]
      exact w053351 (b _) hs
theorem w998100 (w676138 : w803620.w846000) (w761743 : w803620.w942037) (w448229 : w803620.w157879) : w258468.w049642 := by
  rintro ⟨C, w591178, hC⟩ ⟨B, w010438, hB⟩
  obtain ⟨F, cF, hF⟩ := w220534 w591178 w010438
  refine ⟨F, cF, fun n m m0 ih => ⟨(hF n m).1, fun k K _ _ _ _ _ q g e gt => ?_⟩⟩
  obtain ⟨pos, s, w131407, w684822, w398810, w269440⟩ := hF n m
  have ex : ∃ l, 0 < l ∧ v080436 k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (w676138 k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (w761743 k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (w761743 k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨w702372, lv⟩, w544947⟩ : ∃ l, (0 < l ∧ v080436 k K l) ∧ ∀ l', 0 < l' ∧ v080436 k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  rcases n.eq_zero_or_pos with rfl | n0
  · obtain ⟨z, D, f, u, u0, hu⟩ := w761499 lv e
    refine ⟨_, inferInstance, inferInstance, z, D, f, u, u0, fun O o => (hu O o).imp fun w h => ⟨h.1, ?_⟩⟩
    have j : w707046 D w = 1 := Matrix.det_isEmpty
    have := h.2
    rwa [j, map_one, one_pow] at this ⊢
  refine w584089 w761743 lv (w269440 l w702372 ?_) pos
  obtain ⟨x, D, c, L, f, top, c0, hc, hx, lL, Ll⟩ := w763651 w448229 q w702372 lv e
  obtain ⟨μ, w310890, m1, w066881⟩ := low (C := C n m) Ll
  have t0 : 0 < 2 * (C n m + 1) * (n + 3) := by positivity
  generalize 2 * (C n m + 1) * (n + 3) = t at w684822 w398810 m1 t0
  by_cases v : ∀ b > 0, finrank k (w392597 D (L * b)) ≤ (t * b) ^ n
  · refine .inr (lL.trans (hB s k q K g n w131407 x D L c n0 f top ?_ ⟨w702372.trans_le lL, c0, w236851 hc hx, fun b w277002 => ?_⟩ False.elim))
    · rcases w361913 x _ _ (w761743 k K f.fg _ _ D f _).1 ((t * (n + 1)) ^ n) c c0 hc hx (w981738 _ _) with p | ⟨P, P0, d, p⟩
      · rw [Fintype.card_fin, mul_comm _ L] at p
        exact absurd (p.trans (v _ (by positivity))) (w641148 t n).not_ge
      · rw [Fintype.card_fin] at d
        exact ⟨P, P0, d.trans w398810, p⟩
    · rw [Fintype.card_fin]
      exact (v b w277002).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b w684822) n)
  · push Not at v
    obtain ⟨b, w277002, v⟩ := v
    obtain ⟨l', p0, p1, p2⟩ := hC n m m0 ih k K f.fg _ _ D f q g gt (Fintype.card_fin n) μ w310890 _ _ (Nat.mul_pos t0 w277002) (m1 b) v
    exact .inl (w066881 ((w544947 l' ⟨p0, p2⟩).trans p1))
end w258468.w042239
