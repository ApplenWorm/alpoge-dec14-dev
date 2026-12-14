import P.M61470
import P.M32200
import P.M03530
set_option autoImplicit false

namespace w258468.w242230.C
open Set w803620.w013702.v155653
open w803620 (ht v163401)
open w740347.w196953.J (w707046)
theorem w489854 (lim : w803620.w719631) (hres : w803620.w411425) (w824676 : w803620.w999701) (w102785 : w803620.w866873) (w840570 : w803620.w931621) : w258468.C.w032523 := by
  intro L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε w Δ w592866 lo cs f w269440 un hw f' 𝒱 I Θ y h F ι _ _ _ x w571971 uy w010263 hF
  obtain ⟨t, w368920⟩ : ∃ t : ∀ U : ValuationSubring L, U.ValueGroup, t = ht fun i => (x i : L) := ⟨_, rfl⟩
  have t0 : ∀ U, 0 < t U := fun U => w368920 ▸ one_pos.trans_le (le_max_left _ _)
  have w370229 : ∀ (U : ValuationSubring L) j, U.valuation (x j : L) ≤ t U ^ 1 := fun U j => by
    rw [pow_one, w368920]
    exact le_max_of_le_right (Finset.le_sup (f := fun i => U.valuation (x i : L)) (Finset.mem_univ j))
  rw [← w368920]
  have w223984 : 1 < I.valuation y := by
    have := uy.2.1
    rwa [map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 (mt inv_eq_zero.2 uy.1))] at this
  have w774703 : Θ ≠ 0 := fun e => w010263 ((congrArg φ (Subtype.ext ((congrArg (u i * ·) e).trans (mul_zero _)))).trans (map_zero φ))
  refine ⟨fun c d => ⟨⟨⟨v163401 φ {g | (∀ U ∈ 𝒱, U.valuation g ≤ t U ^ d) ∧ I.valuation g ≤ I.valuation y ^ c * t I ^ d}, ?_⟩, 0,
    ⟨fun U _ => (map_zero _).trans_le zero_le, (map_zero _).trans_le zero_le⟩, map_zero φ⟩, ?_⟩,
    ⟨⟨⟨1, ⟨fun U _ => ((map_one _).trans (pow_zero _).symm).le, ((map_one _).trans (by rw [pow_zero, pow_zero, mul_one])).le⟩, map_one φ⟩,
      ⟨1, ⟨fun U _ => ((map_one _).trans (pow_zero _).symm).le, (map_one _).trans_le (w223984.le.trans_eq (by rw [pow_one, pow_zero, mul_one]))⟩, map_one φ⟩,
      fun j => ⟨x j, ⟨fun U _ => w370229 U j, (w370229 I j).trans_eq (by rw [pow_zero, one_mul])⟩, rfl⟩⟩, fun c d c' d' => Submodule.mul_le.2 ?_, ?_⟩,
    fun _ _ => rfl⟩
  · rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨a + b, ⟨fun U m => U.valuation.map_add_le (p.1 U m) (q.1 U m), I.valuation.map_add_le p.2 q.2⟩, map_add φ a b⟩
  · rintro a _ ⟨b, q, rfl⟩
    obtain ⟨a', o, e⟩ := hF ⟨a, rfl⟩
    have s : ∀ U ∈ insert I 𝒱, U.valuation ((a' : L) * b) ≤ U.valuation (b : L) := fun U m => by
      rw [map_mul]
      exact mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (o U m))
    exact ⟨a' * b, ⟨fun U m => (s U (.inr m)).trans (q.1 U m), (s I (.inl rfl)).trans q.2⟩, by rw [map_mul, e, Algebra.smul_def]⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    exact ⟨a * b, ⟨fun U m => (map_mul U.valuation (a : L) b).trans_le ((mul_le_mul' (p.1 U m) (q.1 U m)).trans_eq (pow_add _ _ _).symm),
      (map_mul I.valuation (a : L) b).trans_le ((mul_le_mul' p.2 q.2).trans_eq (by rw [pow_add, pow_add, mul_mul_mul_comm]))⟩, map_mul φ a b⟩
  rintro v P g n r c c' d w271445 n0 w057762 γ hγ ⟨a, p, w986238⟩ ⟨b, q, w779527⟩
  obtain ⟨e1, e2, w694113⟩ := v784864 (v := v) (fun i e => w271445 (Matrix.det_eq_zero_of_column_eq_zero i fun a => (congrArg (Δ a) e).trans (map_zero _)))
    γ g (MvPolynomial.aeval v P) (w707046 Δ v) w010263 r
  have w346507 : w583508 φ (u i * Θ) (φ ⟨_, h⟩) := ⟨h, rfl⟩
  have w744003 : w583508 φ (b : L) _ := ⟨b.2, w779527⟩
  obtain ⟨m, hm, am⟩ := w642595 w102785 w840570 lim hres ε w592866 lo cs f w269440 un hw f' (A := g / ∏ i, v i) (g := a) (η := b * Θ) w271445 n0 w057762 hγ
    (by rw [e1]; exact ⟨a.2, w986238⟩) (by rw [e1, ← e2, mul_left_comm]; exact w744003.mul w346507)
  have w517237 := w556470 lo hm w346507 w010263
  rw [mul_div_mul_left _ _ un.1, w694113] at w517237
  have w096610 := w571971 I (.inl rfl)
  refine ⟨⟨_, w517237.1⟩, ⟨fun U k => ?_, w747348 w840570 f w096610.1 w774703 w096610.2 (am I w096610.1) (mul_pos (pow_pos (one_pos.trans w223984) _) (pow_pos (t0 I) _)).ne'
    (lt_of_le_of_lt p.2 ?_)⟩, w517237.2⟩
  · have w535036 := w571971 U (.inr k)
    exact w583709 w840570 f w535036.1 w774703 w535036.2 (am U w535036.1) w824676 n0 (pow_pos (t0 U) d).ne' ((p.1 U k).trans_eq (pow_mul' _ _ _)) ((q.1 U k).trans_eq (pow_mul' _ _ _))
  · rw [mul_pow, ← pow_mul', ← pow_mul']
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ w223984 (Nat.mul_lt_mul_of_pos_left c.lt_succ_self n0)) (pow_pos (t0 I) _)
end w258468.w242230.C
