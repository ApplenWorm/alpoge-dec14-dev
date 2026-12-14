import P.M55354
import P.M08380
import P.M38482
set_option autoImplicit false

noncomputable section
namespace w258468.w416438
open w803620
section
open IntermediateField Submodule Set Filter Module MvPowerSeries w803620.w852492
def w554734 (n₀ c : ℕ) : Prop := w046856 fun k K _ _ _ => v021549 k K → v775441 k K → ∀ n ≤ n₀, Algebra.trdeg k K = (n : ℕ) → ∀ (U B : Submodule k K) b i, U.FG → B.FG → B ≠ ⊥ → w194778 k (B : Set K) →
  0 < b → 0 < i → b ^ n < finrank k U → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ v775441 F K ∧ ∃ j > 0, ∃ N, Box k F (((U ^ i * B) ^ j :) : Set K) N ∧ b * i * j ≤ c * N
theorem w279451 (w676138 : w803620.w846000) (w786356 : w803620.w785269) (w972652 : w803620.w771207) (w938558 : w803620.w920300) (ord : w803620.w453838) (w938749 : w803620.w250492) (w266859 : w803620.w823793) (cn : w803620.w171515) (n₀ : ℕ) : w554734 n₀ (2 ^ n₀ * (3 * n₀ * (2 * w488808 n₀))) := by
  intro k K _ _ _ _ f w281695 n hn w627172 U B b i fU w953869 w523663 w889255 w277002 i0 hb
  obtain ⟨n', t, ht, e⟩ := w385291 f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans w627172)
  obtain ⟨D, hD, -⟩ := (w676138 k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (w786356.1 k K f _ t D hD).1
  obtain ⟨s, ms, s0, w041592⟩ := (ord k K w281695 _ t D τ U ty fU).1 b hb
  obtain ⟨β, w142726, w564077⟩ := B.exists_mem_ne_zero_of_ne_bot w523663
  have w535036 : U ^ i ≠ ⊥ := pow_ne_zero i fun z : U = ⊥ => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  have w899990 : U ^ i * B ≠ ⊥ := mul_ne_zero w535036 w523663
  have w249025 := (fU.pow i).mul w953869
  obtain ⟨j, w271445, a, ha, cp, hs⟩ := (ord k K w281695 _ t D τ _ ty w249025).2.2 (b * i) (Nat.mul_pos w277002 i0) (2 ^ n') (by positivity) ⟨s ^ i * C β, w370546 (w637111 ms i) (w751369 w142726),
    mul_ne_zero (pow_ne_zero i s0) fun z => w564077 (by simpa using congrArg constantCoeff z), by
      refine le_trans ?_ (((le_order_pow i).trans le_self_add).trans le_order_mul)
      rw [Nat.cast_mul, mul_comm, ← nsmul_eq_mul]
      exact nsmul_le_nsmul_right w041592 i⟩
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.mul_pos w277002 i0) w271445).trans_le ha)
  obtain ⟨F, w824006, w983202, hF⟩ := w938749 k K w281695 _ t D τ _ ty (w249025.pow j) a a0 hs
  have w461042 : v021549 k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.w283778.w642101 le_top f))
  obtain ⟨q, t', ht', e'⟩ := w385291 w461042
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact w824006 (bot_unique fun x m => w281695 x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (w676138 k F w461042 _ t' ht').1
  obtain ⟨τ', ty'⟩ := (w786356.1 k F w461042 _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n₀ := ((trdeg_add_eq k F).trans w627172).le.trans (Nat.cast_le.2 hn)
  obtain ⟨j', p', N, w279451, l⟩ := low w972652 w938558 w266859 cn f w281695 ty' hn (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (w249025.pow j) (pow_ne_zero j w899990)
    (w752021 w899990 (w829455 w535036 w889255) w271445) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, w824006, w983202, j * j', Nat.mul_pos w271445 p', N, by rwa [pow_mul], ?_⟩
  calc b * i * (j * j') = b * i * j * j' := by ring
    _ ≤ 2 ^ n' * a * j' := Nat.mul_le_mul_right _ ha
    _ = 2 ^ n' * (a * j') := by ring
    _ ≤ 2 ^ n₀ * (3 * n₀ * (2 * w488808 n₀) * N) := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hn) l
    _ = _ := by ring
end
open IntermediateField GT w955610 w740347.w196953.J Submodule Set Filter Module w803620.w110002
open Fintype (card)
open w848704 (w687479)
theorem w084595 (w075181 : w803620.w230998) (w761743 : w803620.w942037) {n c : ℕ} (hc : w554734 n c) : ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), w387038 z D → w909576 k K → v775441 F K → ∀ d μ : ℕ, d ≤ n →
    Algebra.trdeg F K = d → w720778 F D μ → w829584 F D d μ →
      ∃ E : IntermediateField F K, v775441 E K ∧ (∃ d' < d, Algebra.trdeg E K = (d' : ℕ)) ∧ w720778 E D (μ + (μ + 1) * c) := by
  rintro k F K σ _ _ _ _ _ _ _ _ _ _ z D f gt g d μ w807418 e ⟨w, w579066, N, w314287, w502155, B⟩ ⟨m, b, w277002, w841755, L⟩
  have := w684624 k F
  have R := w761743 k K f.fg σ z D f
  obtain ⟨i, i0, ne, ge⟩ := (R 0).2.2.2.2.2 gt
  have fg : ∀ m, (span F (w392597 D m : Set K)).FG := fun m => by
    obtain ⟨S, h⟩ := (R m).1
    exact ⟨S, by rw [← h, span_span_of_tower]⟩
  obtain ⟨E, w465394, w349106, j, w271445, M, B', l⟩ := hc F K (v021549.top F f.fg) g d w807418 e _ _ b i (fg m) (fg i)
    (fun h => ne (eq_bot_iff.2 fun x hx => (span_eq_bot.1 h x hx :))) (w390438 ge subset_span) w277002 i0 L
  have M0 : 0 < M := Nat.pos_of_ne_zero (by
    rintro rfl
    have := Nat.mul_pos (Nat.mul_pos w277002 i0) w271445
    omega)
  refine ⟨E, w349106, drop g E w465394 e, M * w + N * (j * (i * m + i)), by positivity, M * N, by positivity, ?_, ?_⟩
  · have a : m + 1 ≤ (μ + 1) * b := by nlinarith
    calc _ = M * w + N * (i * j * (m + 1)) := by ring
      _ ≤ M * (μ * N) + N * (i * j * ((μ + 1) * b)) := by gcongr
      _ = M * (μ * N) + N * ((μ + 1) * (b * i * j)) := by ring
      _ ≤ M * (μ * N) + N * ((μ + 1) * (c * M)) := by gcongr
      _ = _ := by ring
  · have p := ((w075181 k F K (w392597 D w) N).2 B).1 M (M * N) le_rfl
    have q := ((w075181 F E K _ M).2 B').1 N (M * N) (mul_comm _ _).le
    have r := ((w075181 k F K (w392597 D (M * w)) (M * N)).2 (w570544 p (w981738 _ _))).2.2 E (w392597 D (N * (j * (i * m + i))))
      (w570544 q (w183530 (w183530 ((mul_le_mul' (w183530 le_rfl i) le_rfl).trans (w985628 _ _)) j) N))
    exact w570544 r ((R _).2.1 _)
theorem w310048 (sub : w803620.w456900) (w075181 : w803620.w230998) (w761743 : w803620.w942037) (tow : w803620.w111595) {n m c a : ℕ} (hc : w554734 n c) (ha : a = 1 + 2 * c) (m0 : 0 < m) (h : ∀ d < n, H d m) (s : ℕ) :
    ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Algebra w687479 k] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), v021549 w687479 k → w387038 z D → v775441 k K → w909576 k K →
    v775441 F K → ∀ d < s, d ≤ n → Algebra.trdeg F K = (d : ℕ) → ∀ μ > 0, w720778 F D μ → w829584 F D d μ →
      ∃ l > 0, l ≤ (2 * a + 2 + ((2 * a + 2) * m * n + 1 + a)) ^ s * μ ∧ v080436 k K l := by
  induction s with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d p => absurd p d.not_lt_zero
  | succ s hC =>
    intro k F K σ _ _ _ _ _ _ _ _ _ _ _ z D q f w320304 gt g d w398810 w807418 e μ w310890 B L
    obtain ⟨E, w349106, ⟨d', w396367, e'⟩, B'⟩ := w084595 w075181 w761743 hc k F K σ z D f gt g d μ w807418 e B L
    haveI : IsScalarTower k E K := .of_algebraMap_eq fun _ => rfl
    replace B' : w720778 E D (a * μ) := B'.mono (by subst ha; nlinarith)
    have p : 2 * (a * μ) + 2 ≤ (2 * a + 2) * μ := by nlinarith
    rcases w651658 sub w075181 tow q f w320304 gt w349106 m0 (h d' (by omega)) e' B' with r | r
    · exact ⟨_, by positivity, p.trans (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans (Nat.le_self_pow s.succ_ne_zero _))), r⟩
    · obtain ⟨l, w702372, t, r⟩ := hC k E K σ z D q f w320304 gt w349106 d' (by omega) (by omega) e' (((2 * a + 2) * m * n + 1 + a) * μ) (by positivity)
        (B'.mono (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) (r.mono (by
          have : d' ≤ n := by omega
          have y : 1 ≤ μ + a * μ := lt_of_lt_of_le w310890 (Nat.le_add_right _ _)
          exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right m p) this) y).trans_eq (by ring)))
      exact ⟨l, w702372, t.trans (by rw [← mul_assoc, Nat.pow_succ]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))), r⟩
theorem w220534 (cp : w341306.w618655.w087046) : ∃ a : ℕ → ℕ, Primrec a ∧ ∀ n, a n = 1 + 2 * (2 ^ n * (3 * n * (2 * w852492.w488808 n))) := by
  have ad := fun f g a b => ((cp f g).1 a b).1
  have mu := fun f g a b => ((cp f g).1 a b).2.1
  have w857491 := fun f g a b => ((cp f g).1 a b).2.2.1
  have k : Primrec w852492.w488808 := mu _ _ (mu _ _ ((cp id id).1 .id .id).2.2.2 (mu _ _ (.const 2) (w857491 _ _ (.const 3) .id)))
    (w857491 _ _ (ad _ _ (mu _ _ (mu _ _ (.const 2) (w857491 _ _ (.const 2) .id)) (.const 3)) (.const 1)) .id)
  exact ⟨_, ad _ _ (.const 1) (mu _ _ (.const 2) (mu _ _ (w857491 _ _ (.const 2) .id) (mu _ _ (mu _ _ (.const 3) .id) (mu _ _ (.const 2) k)))), fun _ => rfl⟩
theorem w263240 (w676138 : w803620.w846000) (w786356 : w803620.w785269) (w972652 : w803620.w771207) (w938558 : w803620.w920300) (ord : w803620.w453838) (w938749 : w803620.w250492) (w266859 : w803620.w823793) (cn : w803620.w171515) (sub : w803620.w456900) (w075181 : w803620.w230998) (w761743 : w803620.w942037)
    (tow : w803620.w111595) (cp : w341306.w618655.w087046) : w258468.w835588 := by
  obtain ⟨a, pa, ha⟩ := w220534 cp
  have q : Primrec fun p : ℕ × ℕ => a p.1 := pa.comp .fst
  have x : Primrec fun p : ℕ × ℕ => 2 * a p.1 + 2 := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) q) (.const 2)
  refine ⟨fun n m => (2 * a n + 2 + ((2 * a n + 2) * m * n + 1 + a n)) ^ (n + 1), ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.nat_add.comp x (Primrec.nat_add.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp x .snd) .fst)) q)) (Primrec.succ.comp .fst)).to_comp, ?_⟩
  intro n m m0 h k K _ _ _ _ fg σ _ _ z D f _ w770129 g gt cd μ w310890 w b w277002 l r
  obtain ⟨i, i0, ne, -⟩ := (w761743 k K fg σ z D f 0).2.2.2.2.2 gt
  exact w310048 sub w075181 w761743 tow (w279451 w676138 w786356 w972652 w938558 ord w938749 w266859 cn n) (ha n) m0 h (n + 1) k k K σ z D w770129 f g gt g n n.lt_succ_self le_rfl
    (f.tb.cardinalMk_eq_trdeg.symm.trans ((Cardinal.mk_fintype σ).trans (congrArg _ cd))) μ w310890 ⟨i, i0, i, i0, Nat.le_mul_of_pos_left _ w310890, (w075181 k k K _ i).1 ne⟩
    ⟨w, b, w277002, l, by rwa [v857391, span_eq]⟩
end w258468.w416438
