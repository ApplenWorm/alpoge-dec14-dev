import P.M74162
import P.M35410

set_option autoImplicit false
noncomputable section
namespace w872523
open w630365 Module Matrix CategoryTheory MonObj
open w810138.w645496 (w870640)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure w130799 : Prop where
  w502884 : w836032
  num : w181703
  w361913 : w008321
  bas : w228005
  w397363 : w663842
  w676138 : w846000
  w455305 : w316072
  w831843 : w905015
  w380683 : w674062
  up : w335341
  w745928 : w611709
  w083164 : w907607
  res : w411425
  w443008 : w453472
  w578772 : w707379
  w906726 : w973064
  w225839 : w112912
  tsub : w790012
  w933038 : w613787
  w720009 : w518261

theorem w909715 {K : w186652} {A : w864268 K} {g} (Φ : w196953 A g) (u) : w763072 (Φ.up u) := fun n =>
  ⟨u.injective.comp (Φ.w560527 n).1, fun P => by
    obtain ⟨Q, rfl⟩ := u.surjective P
    rw [← map_pow, u.map_eq_one_iff, ← (Φ.w560527 n).2]
    exact exists_congr fun _ => u.injective.eq_iff⟩

namespace w130799
variable (o : w130799) {g d R : ℕ} (s : Sc (32 * (g + 1) ^ 2) R)
include o s

omit o in
theorem le : 4 * g ≤ R := (s.2 g (by nlinarith)).2.2

theorem v844889 {K : w186652} [NumberField K] (A B : w864268 K) (e : v864631 →+* ℂ) (l : finrank ℚ K ≤ d)
    (a : A.v931964 ≤ g) (b : B.v931964 ≤ g) {Φ : w196953 A A.v931964} {Φ' : w196953 B B.v931964} (p : Real e Φ)
    (p' : Real e Φ') : ∃ (k : w870640) (r : w409063 k →* v419327 K) (c : _), v949032 e r ∧ w357444 c ∧ v296077 Φ.L Φ'.L r c (w857491 61 R d) := by
  have q := le s
  obtain ⟨k₁, f₁, d₁, m₁, h₁⟩ := o.w083164 K A A e _ Φ R p s.1 (by omega)
  obtain ⟨k₂, f₂, d₂, -, h₂⟩ := o.w083164 K B B e _ Φ' R p' s.1 (by omega)
  obtain ⟨k, l₁, l₂, f, w614456, c, hc⟩ := o.w397363 k₁ k₂ f₁ f₂
  obtain ⟨r, hr⟩ := o.res K e k fun x => l₁ (m₁ x)
  obtain ⟨χ, hχ⟩ := o.w455305 K
  refine ⟨k, r, c, hr, hc, (o.w502884 _ _ _ Φ.L Φ'.L g R k r c χ (by simp; omega) (by simp; omega) s f hc
    ⟨hχ A e _ Φ p, o.w831843 K A A e _ _ Φ Φ p p, h₁ k l₁ r hr⟩ ⟨hχ B e _ Φ' p', o.w831843 K B B e _ _ Φ' Φ' p' p', h₂ k l₂ r hr⟩
    (o.w831843 K A B e _ _ Φ Φ' p p') (o.w831843 K B A e _ _ Φ' Φ p' p)).mono
    (o.num.1 60 2 61 R _ _ s.1 (by omega) (by omega) (w614456.trans (le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul
      (d₁.trans (Nat.mul_le_mul_left _ l)) (d₂.trans (Nat.mul_le_mul_left _ l))) 2)
      ((o.num.2.1 0 R d s.1).2.2 0 (Nat.zero_le _)).2.2)))⟩

theorem v818318 (h : w857491 99 R d ≤ bound g d) : w857491 61 R d ≤ bound g d ∧ w857491 1 R (w857491 61 R d) ≤ bound g d :=
  ⟨(o.num.1 61 0 99 R _ _ s.1 (by omega) (by omega) (o.num.2.1 0 R _ s.1).1).trans h,
    (o.num.1 1 61 99 R _ _ s.1 (by omega) (by omega) le_rfl).trans h⟩
end w130799

theorem w599363 {α : Type} {S T : Set α} {a b : ℕ} (h : T.encard ≤ a) (l : a ≤ b) (s : S ⊆ T) :
    ∃ F : Finset α, F.card ≤ b ∧ ∀ x, x ∈ F ↔ x ∈ S := by
  have f := (Set.finite_of_encard_le_coe h).subset s
  refine ⟨f.toFinset, le_trans (ENat.natCast_le_natCast.1 ?_) l, fun _ => f.mem_toFinset⟩
  rw [← f.encard_eq_coe_toFinset_card]
  exact (Set.encard_le_encard s).trans h

theorem w050250 (o : w130799) : w251431 := fun g d => by
  rcases d.eq_zero_or_pos with rfl | d₀
  · exact ⟨∅, Nat.zero_le _, by simp, fun K _ A l => absurd l finrank_pos.not_ge⟩
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.v818318 s (h d d₀)
  have q := w130799.le s
  obtain ⟨S, c, m⟩ := w599363 (S := {O | Order (w857491 61 R d) O ∧ v795985 O.toAddSubgroup})
    (o.w361913 (Fin g ⊕ Fin g) R (w857491 61 R d) s.1 (by simp; omega)).1 z.2 fun _ b => ⟨b.1.1, b.2⟩
  refine ⟨S, c, fun O b => ((m O).1 b).1.mono z.1, ?_⟩
  rintro K _ A l rfl
  obtain ⟨e, -⟩ := (o.w443008 K A A (Classical.arbitrary _)).1
  obtain ⟨Φ, p⟩ := o.w676138 K A A e
  obtain ⟨u, hu⟩ := o.up K A A
  obtain ⟨k, r, c, -, -, P⟩ := o.v844889 s A A e l le_rfl le_rfl p p
  obtain ⟨v, O, a₁, a₂, a₃⟩ := P.ord ⊥
  obtain ⟨v', O', b₁, b₂, b₃⟩ := P.ord ⊤
  exact ⟨⟨O, (m O).2 ⟨a₁, a₂⟩, o.w578772 _ _ _ _ _ _ v O (w909715 Φ u) (o.w745928 K A A e _ _ Φ Φ u u p p hu hu) a₃⟩,
    O', (m O').2 ⟨b₁, b₂⟩, o.w578772 _ _ _ A.toGrp _ _ v' O' Φ.w560527 (o.w380683 K A A e _ _ Φ Φ p p) b₃⟩

theorem w763725 (o : w130799) : w177800 := fun g d => by
  rcases d.eq_zero_or_pos with rfl | d₀
  · exact ⟨∅, Nat.zero_le _, by simp, fun K _ A l => absurd l finrank_pos.not_ge⟩
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.v818318 s (h d d₀)
  have q := w130799.le s
  obtain ⟨S, c, m⟩ := w599363 (o.w361913 (Fin g ⊕ Fin g) R (w857491 61 R d) s.1 (by simp; omega)).2 z.2 subset_rfl
  refine ⟨S, c, fun x b => w194980.mono z.1 ((m x).1 b), ?_⟩
  rintro K _ A l rfl σ
  obtain ⟨⟨e, rfl⟩, a, b⟩ := o.w443008 K A A σ
  refine ⟨a, fun Λ hΛ => ?_⟩
  obtain ⟨Φ, p⟩ := o.w676138 K A A e
  obtain ⟨k, r, c, -, -, P⟩ := o.v844889 s A A e l le_rfl le_rfl p p
  obtain ⟨v, j, E, a₁, a₂, a₃⟩ := P.w375690
  obtain ⟨Q, hQ⟩ := b e _ Φ Λ p hΛ
  exact ⟨_, j, E, o.bas _ _ Λ Q _ j v hQ a₁, a₂, (m _).2 a₃⟩

theorem w484720 (o : w130799) : v227629 := fun g d K _ A B l a b => by
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.v818318 s (h d (finrank_pos.trans_le l))
  have q := w130799.le s
  obtain ⟨e, -⟩ := (o.w443008 K A A (Classical.arbitrary _)).1
  obtain ⟨Φ, p⟩ := o.w676138 K A A e
  obtain ⟨Φ', p'⟩ := o.w676138 K B B e
  obtain ⟨u, hu⟩ := o.up K A A
  obtain ⟨u', hu'⟩ := o.up K B B
  obtain ⟨k, r, c, hr, hc, P⟩ := o.v844889 s A B e l a b p p'
  have w : w857491 61 R d ^ card (w595962.v589840 A.v931964) ≤ bound g d :=
    ((o.num.2.1 0 R _ s.1).2.2 _ (by simp; omega)).2.1.trans z.2
  have P' := P.mono z.1
  have D := o.w380683 K A B e _ _ Φ Φ' p p'
  have D₀ := o.w380683 K A A e _ _ Φ Φ p p
  have T := o.w933038 K A A e _ Φ k r c _ _ hr hc w P.tor
  exact ⟨⟨o.w906726 _ _ _ _ A.toGrp B.toGrp _ _ _ _ _ Φ.w560527 Φ'.w560527 D w (P.iso ⊤),
    o.w906726 _ _ _ _ _ _ _ _ _ _ _ (w909715 Φ u) (w909715 Φ' u') (o.w745928 K A B e _ _ Φ Φ' u u' p p' hu hu') w (P.iso ⊥)⟩,
    (o.w225839 K A B _ _ Φ Φ' _).1 D P'.w718030, o.tsub K A A _ Φ _ D₀ P'.sub P'.w844389, (o.w225839 K A B _ _ Φ Φ' _).2 D₀ P'.w373349,
    T, o.w720009 K A A Φ _ T⟩

end w872523
