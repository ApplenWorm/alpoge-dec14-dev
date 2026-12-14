import P.M91914
import P.M12302
import P.M36025

set_option autoImplicit false
noncomputable section
namespace w581521.H.w328453
open w810138.w250134 w581521.N
variable {σ K L : Type} [Field K] [Field L] [CharZero L] [IsAlgClosed L] [Fintype σ] {n : ℕ} {T : σ → L}
  {W : ValuationSubring ℂ} {q : w455416 T →+* ℂ} {V : ValuationSubring L}

theorem v387518 (hT : IsTranscendenceBasis ℚ T) (hq : ∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1))
    {α β : L} (ha : α ∈ w455416 T) (hb : β ∈ w455416 T) (w277002 : W.valuation (val q β) ≠ 0)
    (h : ∀ O, w385834 (w059768 T) V O → O.valuation α ≤ O.valuation β) : W.valuation (val q α) ≤ W.valuation (val q β) ∧
      (W.valuation (val q α) = W.valuation (val q β) → ∀ O, w385834 (w059768 T) V O → O.valuation α = O.valuation β) := by
  have := hT.isAlgebraic_field
  have w564077 : β ≠ 0 := fun e => w277002 (by rw [e, v767216, map_zero])
  obtain ⟨w, w674330, w247127, w399631⟩ := w815428 (w042532 hT.1) (w713358 V fun i => (hq ⟨_, w237514 T i⟩).2.1) (f := α / β) fun O t =>
    O.mem_of_valuation_le_one _ (map_div₀ O.valuation α β ▸ div_le_one_of_le₀ (h O t) zero_le)
  have a1 := w925199.2 w674330
  have a2 := w925199.2 w399631
  have e : w * α = w * (α / β) * β := by field_simp
  have e' := congrArg (fun b => W.valuation (val q b)) e
  simp only [v939105 q a1 ha, v939105 q a2 hb, map_mul] at e'
  rw [w273828 q a1, (v759039 (hq _).1).eq_or_lt.resolve_right fun l => ((hq ⟨w, a1⟩).2.2.2 l).ne w247127, one_mul, w273828 q a2] at e'
  refine ⟨e'.trans_le (mul_le_of_le_one_left' (v759039 (hq _).1)), fun p O t => ?_⟩
  have := congrArg O.valuation e
  rwa [map_mul, map_mul, (v759039 (w385834.v703851 t a1)).eq_or_lt.resolve_right fun l => (t.2 _ w674330 l).ne w247127,
    (v759039 (w385834.v703851 t a2)).eq_or_lt.resolve_right fun l => ((hq ⟨_, a2⟩).2.2.1 (t.2 _ w399631 l)).ne
      (mul_right_cancel₀ w277002 (by rw [← e', p, one_mul])), one_mul, one_mul] at this

theorem w040329 (w723203 : w632331) (fac : w739881) {j : K →+* L} {Ψ : Finset K} {N e A E : ℕ} {a : K → ℕ} {t : Fin n → K} {i₀ : σ} {f : Fin n → σ}
    (hT : IsTranscendenceBasis ℚ T) (e0 : 0 < e) (w465394 : 0 < E) (hΨ : ∀ ψ ∈ Ψ, N * ψ ∈ w455416 t)
    (he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ e) (j ψ) = j ψ)
    (hf : ∀ i, f i ≠ i₀ ∧ j (t i) = T i₀ ^ (e * E * a (t i)) * T (f i))
    (hq : ∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1)) (q0 : val q (T i₀) ≠ 0)
    (w087246 : W.valuation (val q (T i₀)) < 1) (hN : W.valuation ((N * (e * E * A).factorial : ℕ) : ℂ) = 1)
    (ha : ∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (val q (N * j ψ)) = W.valuation (val q (T i₀)) ^ (e * E * a ψ)) :
    w632472 j {O | w385834 (w059768 T) V O} (T i₀ ^ (e * E)) A N a t Ψ := by
  have := hT.isAlgebraic_field
  have : Nonempty σ := ⟨i₀⟩
  have w317680 := w237514 T i₀
  have p0 : 0 < W.valuation (val q (T i₀)) := zero_lt_iff.2 (W.valuation.ne_zero_iff.2 q0)
  have pl := fun a b : ℕ => pow_le_pow_iff_right_of_lt_one₀ (m := a) (n := b) p0 w087246
  have az : ∀ ψ ∈ Ψ, N * j ψ ∈ w455416 T := fun ψ m => w034976.2 fun O o => by
    have := w034976.1 (hΨ ψ m) (O.comap j) fun i => show j _ ∈ O from (hf i).2 ▸ mul_mem (pow_mem (o _) _) (o _)
    rwa [ValuationSubring.mem_comap, map_mul, map_natCast] at this
  rw [Nat.cast_mul, map_mul] at hN
  have w687516 : ∀ m : ℕ, W.valuation m = 1 → V.valuation m = 1 := fun m h => (w868482 _ m).eq_or_lt.resolve_right fun l =>
    ((hq m).2.2.1 l).ne (by rwa [map_natCast])
  have n1 : ∀ O, w385834 (w059768 T) V O → O.valuation N = 1 := fun O t => (w868482 _ N).eq_or_lt.resolve_right fun l =>
    (t.2 _ (w925199.1 (natCast_mem _ N)) l).ne (w687516 N (v912168 (w868482 _ _) (w868482 _ _) hN))
  have w570428 : ∀ O, w385834 (w059768 T) V O → ∀ b, O.valuation (N * b) = O.valuation b := fun O t b => by rw [map_mul, n1 O t, one_mul]
  have w857491 : ∀ (O : ValuationSubring L) c, O.valuation (T i₀ ^ (e * E)) ^ c = O.valuation (T i₀ ^ (e * E * c)) := fun O c => by
    rw [pow_mul _ (e * E), map_pow _ _ c]
  have qp : ∀ c, W.valuation (val q (T i₀ ^ c)) = W.valuation (val q (T i₀)) ^ c := fun c => by rw [v855644 q w317680, map_pow]
  have u1 : ∀ ψ ∈ Ψ, (∀ O, w385834 (w059768 T) V O → O.valuation (j ψ) ≤ O.valuation (T i₀ ^ (e * E * a ψ))) →
      v174850 j {O | w385834 (w059768 T) V O} (T i₀ ^ (e * E)) (a ψ) ψ := fun ψ m h O t => by
    rw [w857491, ← w570428 O t]
    exact (v387518 hT hq (az ψ m) (pow_mem w317680 _) (qp _ ▸ pow_ne_zero _ p0.ne') fun O t => (w570428 O t _).trans_le (h O t)).2
      ((ha ψ m).2.trans (qp _).symm) O t
  have w780697 : ∀ ψ ∈ Ψ, ∀ c, (∀ O, w385834 (w059768 T) V O → O.valuation (j ψ) = O.valuation (T i₀ ^ c)) →
      v174850 j {O | w385834 (w059768 T) V O} (T i₀ ^ (e * E)) (a ψ) ψ := fun ψ m c h => u1 ψ m fun O t => by
    have := (v387518 hT hq (pow_mem w317680 c) (az ψ m) ((ha ψ m).2 ▸ pow_ne_zero _ p0.ne') fun O t => ((w570428 O t _).trans (h O t)).ge).1
    rw [qp, (ha ψ m).2, pl] at this
    rw [h O t, map_pow, map_pow]
    exact pow_le_pow_of_le_one zero_le (v759039 (w385834.v703851 t w317680)) this
  refine ⟨fun O t => v759039 (w385834.v703851 t (pow_mem w317680 _)), fun O t => O.mem_of_valuation_le_one _ (by rw [map_inv₀, n1 O t, inv_one]),
    fun O t i => ?_, fun ψ m => (ha ψ m).1, fun ψ m h => u1 ψ m fun O t => w857491 O _ ▸ h O t,
    fun ψ m c h => w780697 ψ m _ fun O t => (h O t).trans (w857491 O c), fun ψ m ψ' m' d l => ?_, fun ψ m u h => ?_⟩
  · rw [w857491, (hf i).2, map_mul]
    exact mul_le_of_le_one_right' (v759039 (w385834.v703851 t (w237514 T _)))
  · have := W.valuation.map_sub_le (ha ψ m).2.le ((ha ψ' m').2.trans_le ((pl _ _).2 (Nat.mul_le_mul_left _ l)))
    rw [← v701206 q (az ψ m) (az ψ' m'), ← mul_sub, ← map_sub, (ha _ d).2, pl] at this
    exact Nat.le_of_mul_le_mul_left this (mul_pos e0 w465394)
  refine (fac σ L T hT i₀ V (j ψ) (e * E * A) (fun i => (hq ⟨_, w237514 T i⟩).2.1)
    (fun z => pow_ne_zero _ p0.ne' (by rw [← (ha ψ m).2, z, mul_zero, v767216, map_zero]))
    (w687516 _ (v912168 (w868482 _ _) (w868482 _ _) ((mul_comm _ _).trans hN))) (fun O t => ⟨w616424 (n1 O t) (w385834.v703851 t (az ψ m)),
      fun g hg => ?_⟩) fun O t => O.mem_of_valuation_le_one _ (map_div₀ O.valuation _ _ ▸ div_le_one_of_le₀ (w857491 O A ▸ h O t) zero_le)).elim
    fun c h => w780697 ψ m c fun O t => (h.2 O t).trans (map_pow _ _ _).symm
  obtain z | l := (v759039 (w385834.v703851 t w317680)).eq_or_lt
  · obtain ⟨π, hπ, o⟩ := t.1
    exact u O t (by rw [map_pow, z, one_pow]) g.toRingEquiv (w069928 (w042532 hT.1) hπ o hg) fun i => show g _ = _ by
      rw [(hf i).2, map_mul, map_pow, w521144, w521144]
  · obtain ⟨κ, w456038, w475049, -, w303567⟩ := w723203 σ L T hT i₀ e O {j ψ} g.toRingEquiv e0 (w385834.over t l) (w521144 g) fun b hb => hg b (w925199.1 hb)
    exact (w303567 _ (Finset.mem_singleton_self _)).trans (he κ (fun i => by
      rw [(hf i).2, mul_assoc, pow_mul, map_mul, map_pow, w456038, w475049 _ (hf i).1]) ψ m)

theorem w449946 : w605200 := by
  intro w723203 fac sh n K _ _ _ x Φ hx hΦ
  classical
  obtain ⟨Ψ, B, N, sub, w314287, hΨ, hB, H⟩ := w097175 sh n x Φ hx hΦ
  obtain ⟨M, M0, hM⟩ := w405995 ((Fintype.piFinset fun _ : Fin n => Ψ) ×ˢ (Ψ ∪ B)) Prod.fst Prod.snd
  choose! s _ hs using fun (t : Fin n → K) b (h : b ∈ w455416 t) => conj h
  have w050441 := mul_pos w314287 M0
  refine ⟨Ψ, _, (((Fintype.piFinset fun _ : Fin n => Ψ) ×ˢ Ψ).sup fun p => (s p.1 ((N * M : ℕ) * p.2)).card).factorial, sub, w050441,
    Nat.factorial_pos _, hΨ, fun a => (H a).imp fun t w731930 => ?_⟩
  have w564880 : ∀ b ∈ w455416 x, b ∈ w377109 t := fun b h => w160371.2 fun O o r => w034976.1 h O (w731930.int O o (by simpa using r (N : ℚ)⁻¹))
  have mt := Fintype.mem_piFinset.2 w731930.mem
  have az : ∀ b ∈ Ψ ∪ B, (N * M : ℕ) * b ∈ w455416 t := fun b h => by
    rw [Nat.cast_mul, mul_assoc]
    exact mul_mem (natCast_mem _ N) (hM (t, b) (Finset.mem_product.2 ⟨mt, h⟩)
      (w564880 b ((Finset.mem_union.1 h).elim (fun h => (hΨ b h).2) (hB b))))
  have w078050 := fun ψ m => az ψ (Finset.mem_union_left _ m)
  refine ⟨w782945 hx fun i => w564880 _ (w237514 x i), w731930.mem, w078050, fun L _ _ _ j => ?_⟩
  have he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ (((Fintype.piFinset fun _ : Fin n => Ψ) ×ˢ Ψ).sup
      fun p => (s p.1 ((N * M : ℕ) * p.2)).card).factorial) (j ψ) = j ψ := fun ι h ψ m => by
    have := w443008 ((s t ((N * M : ℕ) * ψ)).image j) (fun i => Finset.mem_image.2 (hs t _ (w078050 ψ m) L j (ι ^ i) fun k => w173725 (h k) i))
      (Finset.card_image_le.trans (Finset.le_sup (f := fun p : (Fin n → K) × K => (s p.1 ((N * M : ℕ) * p.2)).card)
        (b := (t, ψ)) (Finset.mem_product.2 ⟨mt, m⟩)))
    rw [map_mul j, map_natCast j, map_mul, map_natCast] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 w050441.ne') this
  refine ⟨fun ι h => ⟨he ι h, (w731930.w883369 L j ι h).imp And.left fun ⟨ψ, m, ψ', m', b, hb, e⟩ => ⟨ψ, m, ψ', m', _,
    az b (Finset.mem_union_right _ hb), by rw [map_mul j, map_natCast, mul_left_comm, e]⟩⟩,
    fun σ _ T i₀ f W q V A E hT w465394 hf hq q0 w087246 hN ha O o ψ m => ?_⟩
  rw [pow_mul, ← map_pow]
  exact w731930.ord L j _ _ A ((w040329 w723203 fac hT (Nat.factorial_pos _) w465394 w078050 he hf hq q0 w087246 hN ha).mono w050441 (dvd_mul_right _ _)
    (fun i => ⟨i, rfl⟩) subset_rfl) ψ m O o

theorem w810320 : w550691 := w449946 w723203 w627670 v783589.w381272

end w581521.H.w328453
