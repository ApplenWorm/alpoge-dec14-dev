import P.M61470
import P.M75970
import P.M69536

set_option autoImplicit false
namespace w258468.w372792.C
open IntermediateField Set w803620 w740347.w196953.J w258468.W w258468.w329800.W
open w955610 (Over)

theorem w511153 (w147498 : w258468.W.w108480) (w499190 : w803620.w681056) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {u : σ → K}
    {E : σ → Derivation k K K} (f : w387038 u E) {T : Finset K} (w744651 : 0 ∉ T) {O : ValuationSubring K} (o : Over k O) :
    ∃ (A : Finset K) (β : K) (h : σ → K), (∀ b ∈ A, b ∈ O) ∧ w873598 k (T : Set K) A β h := by
  obtain ⟨c, -, hc⟩ := w147498
  have f' := w252179 f (Fintype.equivFin σ).symm
  obtain ⟨s, θ, a, b, d, e, g⟩ := v319415 w499190 f' T
  obtain ⟨Ξ, -, -, w321856⟩ := hc s _ k K _ θ T ⟨a, f'.tb, b, d, e, w744651, fun t m => g t (by simpa using m)⟩
  obtain ⟨A, β, h, -, m, ⟨p, q, D, w900527, r⟩⟩ := w321856 O o
  exact ⟨A, β, h ∘ Fintype.equivFin σ, m, ⟨p.1, p.2.1, fun i => p.2.2 _⟩, fun O o m v t ht => q O o m v t (ht.imp_right fun x => range_comp_subset_range _ _ x),
    _, w252179 w900527 _, fun i => r _⟩

theorem w072485 (w147498 : w258468.W.w108480) (w342257 : w258468.W.w560818) (w457624 : w258468.W.w296086) (w758666 : w258468.W.w300620) (w170514 : w258468.w786402) (w676138 : w803620.w846000) (w824676 : w803620.w999701) (w102785 : w803620.w866873) (w107538 : w803620.w951829)
    (w840570 : w803620.w931621) (w499190 : w803620.w681056) (log : w803620.w938007) : w258468.C.w783174 := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε w Δ _ lo cs f d p w398963 f' A μ g m m0 ⟨_, _, ⟨w871664, D, w900527, w374330⟩, w925767, only⟩ ⟨T, hT⟩ one w656176
  obtain rfl : D = E := (w676138 k L f.fg σ u f.tb).1.unique w900527 f
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  have u0 := f.tb.1.ne_zero i
  have int : w231743 k A (u i ^ (m + 1) * g) := w342257 k L f.fg σ u D f A (w949994.W.v784864 f.tb w871664) _ fun U pa => by
    have w435535 := fun a => (w457624 k L f.fg σ A U (D a) pa).1 (w381701 k A) (fun b => w095182) (w911543 f.tb w871664)
    obtain ⟨w228282, t, j, dt, -⟩ := pa
    obtain ⟨o, -, ⟨π, q⟩, -⟩ := w102785 k L f.fg σ U t j dt
    have w160708 := (w170514 k L f.fg σ u D f U u o.2 ⟨fun j => w228282 _ (w871664 j), D, f, fun a => w435535 a fun x hx => ⟨hx U o.2 w228282, w374330 a x hx⟩⟩).2.1
    simp only [w499968 f, map_one, one_pow, mul_one] at w160708
    have a := v911437 (w656176 U o π q)
    rcases ((U.valuation_le_one_iff _).2 (w228282 _ (w871664 i))).eq_or_lt with e | l
    · rw [one U o w228282 e, w141647, pow_zero, mul_one, w160708] at a
      exact mul_mem (pow_mem (w228282 _ (w871664 i)) _) ((U.valuation_le_one_iff _).1 a)
    · refine (U.valuation_le_one_iff _).1 (le_trans ?_ ((w160708 _ _ _).1 (w000499 q a)))
      rw [mul_comm, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul' le_rfl (pow_le_pow_left' (q.2.2 _ l) _)
  have w968591 : Over k O := fun c => (cs c).1
  refine ⟨fun U n o => ?_, int O w968591 w925767, fun P o π q => ?_⟩
  · have pl : (∀ a ∈ A, a ∈ U) → w588642 D U 1 (u i)⁻¹ 1 := fun w228282 => (v798554 w676138 w102785 w824676 w107538 f o fun j => w228282 _ (w871664 j)).resolve_right fun x => n (only U w228282 x)
    refine ⟨fun π q => ?_, pl⟩
    rw [w514658]
    by_cases w228282 : ∀ a ∈ A, a ∈ U
    · have := ((pl w228282).pow (m + 1)).smul (g' := u i ^ (m + 1) * g * π ^ m) (γ' := 1) (by
        rw [one_pow, mul_one, U.valuation_le_one_iff]
        exact mul_mem (int U o.2 w228282) (pow_mem ((U.valuation_le_one_iff _).1 q.2.1.le) _))
      rwa [mul_one, mul_comm, mul_assoc, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ u0)] at this
    · obtain ⟨a, x⟩ := not_forall.1 w228282
      obtain ⟨ha, x⟩ := Classical.not_imp.1 x
      exact w403882 q x (w269537 (w000499 q (w656176 U o π q)) ⟨a, ha⟩)
  rw [w514658]
  obtain ⟨Q, hQ⟩ := comp φ P
  have w220442 : Over k Q := fun c => (hQ _).2 ⟨(cs c).1, (cs c).2 ▸ o.2 c⟩
  have w237965 : π ∈ P := (P.valuation_le_one_iff _).1 q.2.1.le
  by_cases w377109 : ∀ a ∈ A, a ∈ Q
  · refine w813940 f' (fun j => ?_) (mul_mem ((hQ _).1 (int Q w220442 w377109)).2 (pow_mem w237965 _))
    obtain ⟨j, rfl⟩ := ε.surjective j
    exact (w398963 j).2 ▸ ((hQ _).1 (w377109 _ (w871664 j.1))).2
  obtain ⟨a, x⟩ := not_forall.1 w377109
  obtain ⟨ha, x⟩ := Classical.not_imp.1 x
  classical
  obtain ⟨B, β, h, w656049, w130284⟩ := w511153 w147498 w499190 f (Finset.notMem_erase 0 T) w220442
  obtain ⟨D', w941228, -⟩ := w130284.w107538
  have w847787 := ((w676138 k L f.fg σ h w941228.tb).2 u D f).1
  have H : w231743 k B (a * g * ((∏ j, h j) / w707046 D h) ^ (m + 1)) := w342257 k L f.fg σ u D f B (w949994.W.v784864 w941228.tb w130284.mem.2.2) _ fun U pa => by
    obtain ⟨c1, c2⟩ := (w758666 k L f.fg σ h D' w941228 _ B β w130284).2 U pa
    obtain ⟨w287712, t, j, dt, -⟩ := pa
    obtain ⟨o, -, ⟨π, q⟩, -⟩ := w102785 k L f.fg σ U t j dt
    rcases ((U.valuation_le_one_iff _).2 (w287712 _ w130284.mem.1)).eq_or_lt with e | l
    · have b := w269537 (w656176 U o π q) ⟨a, ha⟩
      rw [hT U o fun t m => ?_, w141647, pow_zero, mul_one, (w170514 k L f.fg σ u D f U h o.2 (c1 e)).2.1, one_mul, ← map_pow,
        ← w949994.W.w269440 (pow_ne_zero _ w847787)] at b
      · rw [div_pow, mul_div_left_comm]
        exact mul_mem (pow_mem (prod_mem fun j _ => w287712 _ (w130284.mem.2.2 j)) _) b
      · by_cases z : t = 0
        · exact z ▸ U.zero_mem
        · exact (U.valuation_le_one_iff _).1 (w130284.unit U o.2 w287712 e t (Or.inl (Finset.mem_erase.2 ⟨z, m⟩))).le
    · exact w553964 w676138 w102785 w840570 f w941228 dt (c2 l) fun π q => (mul_assoc a g _).symm ▸ w269537 (w000499 q (w656176 U o π q)) ⟨a, ha⟩
  obtain ⟨w386833, HP⟩ := (hQ _).1 (H Q w220442 w656049)
  obtain ⟨r, w485201, hr⟩ := w674535 w676138 w102785 w824676 w107538 log φ lo ε cs f d p w398963 f' (fun b => ((hQ _).1 (w656049 _ (w130284.mem.2.2 b))).1) w941228.tb.1.ne_zero
  refine w403882 q (a := φ ⟨a, w925767 a ha⟩) (fun y => x ((hQ a).2 ⟨_, y⟩)) ?_
  have := ((hr P π o q).pow (m + 1)).smul (γ' := 1) (by rw [one_pow, mul_one]; exact (P.valuation_le_one_iff _).2 HP)
  rw [mul_one, mul_pow, ← mul_assoc, ← map_pow, ← map_mul] at this
  rw [← mul_assoc, ← map_mul]
  convert this using 3
  have P0 : ∏ j, h j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => w941228.tb.1.ne_zero j
  refine Subtype.ext (show a * (u i ^ (m + 1) * g) = a * g * ((∏ j, h j) / w707046 D h) ^ (m + 1) * (r : L) ^ (m + 1) from ?_)
  rw [w485201, mul_assoc _ _ (_ ^ _), ← mul_pow, mul_left_comm _ (u i), div_mul_div_cancel₀ w847787, div_self P0]
  ring

end w258468.w372792.C
