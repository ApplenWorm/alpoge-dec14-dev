import P.M11232
import P.M30568

noncomputable section

open Matrix IntermediateField Set w803620 w740347.w196953.J

namespace w675311.K

open w557516 in
theorem w244967 : w914356 → v420879 → w996063 → w998795 → Germ → w701582 := by
  intro o w147498 w744206 w109143 w656176 k E _ _ _ _ n q z D y μ a w059429 l x al
  obtain ⟨𝒜, h1, h2, h3, h4⟩ := w147498 k E n q z D y μ a w059429
  choose u i hd using fun p : 𝒜 => h1 p.1 p.2
  have w379032 : ∀ {S : ValuationSubring E → Prop}, {O ∈ 𝒜 | S O}.Finite → {p : 𝒜 | S p.1}.Finite := fun h =>
    (h.preimage Subtype.val_injective.injOn).subset fun p hp => ⟨p.2, hp⟩
  have hf : ∀ f, {p : 𝒜 | f ∉ p.1}.Finite := fun f => w379032 (h2 f)
  have fa : ∀ {m : ℕ} (y : Fin m → E), {p : 𝒜 | ¬ ∀ j, y j ∈ p.1}.Finite := fun y =>
    (finite_iUnion fun j => hf (y j)).subset fun p hp => by simpa using hp
  obtain ⟨ord, t, Γ, H, K, ho, ht', hΓ, hH, hK, H0, un, w774495⟩ := v319415 o.w676138 o.w102785 o.w840570 o.w499190 a (fun p : 𝒜 => p.1) u i hd hf (w379032 h3)
    (fun p => μ p.1) ((fa y).subset fun p hp hn => hp (w059429.2.1 _ hn)) x al
  rcases w744206 𝒜 Γ H K H0 un with ⟨N, w314287, γ, m, le⟩ | ⟨w, w579066, w638053, w649723, wK⟩
  · obtain ⟨g, w586492, hg⟩ := w774495 N γ m le
    exact .inl ⟨N, w314287, g, w586492, w641148 fun j => h4 N _ fun O hO π hπ => hg j ⟨O, hO⟩ π hπ⟩
  refine .inr ?_
  have w269440 := fun p : 𝒜 => o.w102785 k E a.fg _ p.1 (u p) (i p) (hd p).1
  choose v w173738 hπ w573381 using fun p : {p : 𝒜 // 0 < w p} =>
    w109143 E (AlgebraicClosure E) p.1.1 (u p.1 (i p.1)) (w p.1) (w269440 p.1).1.1 (hd p.1).2 p.2
  choose F ξ hg using fun p : {p : 𝒜 // 0 < w p} =>
    w656176 k E (AlgebraicClosure E) n (μ p.1.1) p.1.1 (u p.1) (i p.1) (v p) a.fg (hd p.1).1 (hd p.1).2 (w173738 p) (w573381 p)
  have w389279 : ∀ p, ∀ b ∈ p.1.1, v p (algebraMap E (AlgebraicClosure E) b) ≤ 1 := fun p b hb => by
    have := (w573381 p b 1).2 (by rw [map_one]; exact (p.1.1.valuation_le_one_iff _).2 hb)
    rwa [map_one, map_one] at this
  have w807285 : ∀ {S : 𝒜 → Prop}, {p | S p}.Finite → {p : {p : 𝒜 // 0 < w p} | S p.1}.Finite := fun h =>
    h.preimage Subtype.val_injective.injOn
  let A : w613573 E (AlgebraicClosure E) :=
    { P := {p : 𝒜 // 0 < w p}
      e := fun _ => algebraMap E _
      v := v
      w173738 := w173738
      nat := fun p c c0 => by
        have w090228 : (c : k) ≠ 0 := Nat.cast_ne_zero.2 c0
        have e : p.1.1.valuation (algebraMap k E c) = p.1.1.valuation 1 := by
          rw [map_one]
          exact v511997 ((map_ne_zero _).2 w090228) ((w269440 p.1).1.2 _) (by rw [← map_inv₀]; exact (w269440 p.1).1.2 _)
        have := le_antisymm ((w573381 p _ _).2 e.le) ((w573381 p _ _).2 e.ge)
        rwa [map_natCast, map_natCast, map_one, map_one] at this
      fin := fun b => (w807285 (hf b)).subset fun p hp hb => absurd (w389279 p b hb) (not_le.2 hp)
      prod := fun b w277002 => by
        obtain ⟨γ, m, hγ⟩ := hΓ b w277002
        have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (v p (algebraMap E (AlgebraicClosure E) b)) = -(w p.1 * γ p.1) := fun p => by
          rw [(ho p.1).v222264 (hπ p) (w573381 p) w277002, hγ, Rat.cast_intCast]
        rw [finsum_congr e, finsum_neg_distrib, w473002 w w579066, w638053 γ m, neg_zero] }
  let X : v383891 k (AlgebraicClosure E) n μ := ⟨A, fun p => p.1.1, F, ξ, fun _ => rfl, hg⟩
  have dl : ∀ p : {p : 𝒜 // 0 < w p}, (X.co z p).det ≠ 0 ∧ Real.log (v p (X.co z p).det) = -(w p.1 * K p.1) := fun p => by
    obtain ⟨u', i', D', s, d', h', a', hA, -, hs⟩ := (hg p).frame
    have := w541933 o.w676138 o.w102785 o.w840570 a (hd p.1).1 (ho p.1) (hπ p) (w573381 p) d' h' a' (A := X.co z p) (fun j b => hA j (z b)) hs
    refine ⟨this.1, this.2.trans ?_⟩
    rw [hK]; push_cast; rfl
  refine ⟨X, ⟨fun p => (dl p).1, (w807285 ((fa z).union K.support.finite_toSet)).subset fun p hp => ?_⟩, ?_, ?_⟩
  · by_contra hn
    have n1 : ∀ j, z j ∈ p.1.1 := not_not.1 fun h => hn (.inl h)
    have w570428 : K p.1 = 0 := Finsupp.notMem_support_iff.1 fun h => hn (.inr h)
    refine hp ⟨fun j b => ((hg p).keep j _ ((hg p).sub (z b))).2 (w389279 p _ (n1 b)), ?_⟩
    have e := (dl p).2
    rw [w570428, Rat.cast_zero, mul_zero, neg_zero] at e
    exact Real.eq_one_of_pos_of_log_eq_zero ((v p).pos (dl p).1) e
  · have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (⨆ j, v p (algebraMap E (AlgebraicClosure E) (w341306.v122109 x j))) = w p.1 * H p.1 :=
      fun p => by
        rw [w793327 (ht' p.1) (w573381 p), (ho p.1).v222264 (hπ p) (w573381 p) (w906045 (ht' p.1)), hH]
        push_cast; ring
    exact (finsum_congr e).trans ((w473002 w w579066 H).trans w649723)
  · have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (w225675 (v p) (X.co z p * (1 : Matrix (Fin n) (Fin n) E).map
        (algebraMap E (AlgebraicClosure E)))) = -(w p.1 * K p.1) := fun p => by
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
        ((o.loc _ (Fin n) (Fin n) Unit (v p) (w173738 p)).1 1 (X.co z p) 1).2.2.2 id (fun j hj => absurd ⟨j, rfl⟩ hj), submatrix_id_id]
      exact (dl p).2
    refine le_trans (le_of_eq ?_) wK
    refine (congrArg Neg.neg (finsum_congr e)).trans ?_
    rw [finsum_neg_distrib, neg_neg, w473002 w w579066]

end w675311.K
