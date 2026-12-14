import P.M03524
import P.M32477

noncomputable section

open MvPolynomial w341306 w675311.w785506 w675311.w335229 w675311.w124916 w740347.w196953.J

namespace w675311.G

def w557413 {K R : Type} [Field K] [Field R] [Algebra K R] (B : Subalgebra K R) (O : ValuationSubring R) : Prop :=
  ∀ a ∈ B, a ∈ O ∧ (O.valuation a = 1 → a⁻¹ ∈ B)

def w454377 : Prop := ∀ (N : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (x : Fin N → R) (O : ValuationSubring R),
  x ≠ 0 → Over K O → ∃ B : Subalgebra K R, (B : Set R) = v349236 K x O ∧ w557413 B O ∧
    (∃ l, x l ≠ 0 ∧ ∀ j, x j / x l ∈ O) ∧ ∀ l, x l ≠ 0 → ((∀ j, x j / x l ∈ O) → ∀ j, x j / x l ∈ B) ∧
      ∀ B' : Subalgebra K R, w557413 B' O → (∀ j, x j / x l ∈ B') → B ≤ B'

def w473805 {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (n : ℕ) (x : Fin N → R) : Prop :=
  ∃ (d : ℕ) (I : Ideal (v288669 N K)), w403748.w755449 n I ∧ (∀ f, f ∈ I ↔ v795985 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    w199692 I x

def w449565 {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (x : Fin N → R) (D : Fin n → Derivation K R R)
    (O : ValuationSubring R) (u : Fin n → R) : Prop := (∀ j, u j ∈ v349236 K x O) ∧ w707046 D u ≠ 0 ∧
  ∀ u' : Fin n → R, (∀ j, u' j ∈ v349236 K x O) → O.valuation (w707046 D u') ≤ O.valuation (w707046 D u)

def w452380 (Q : ∀ (N n : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (_ : Fin N → R) (_ : Fin n → Derivation K R R)
    (_ : ValuationSubring R), Prop) : Prop := ∀ (N n : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R]
  (x : Fin N → R) (z : Fin n → R) D (O : ValuationSubring R), w473805 (K := K) n x → w803620.w387038 z D → Over K O → Q N n K R x D O

def w549447 : Prop := w452380 fun _ _ K R _ _ _ x D O => (∃ u, w449565 x D O u ∧
  ∀ m g, GT.v703907 D m g → g / w707046 D u ^ m ∈ v349236 K x O) ∧
    ∀ a : R, (∀ O' : ValuationSubring R, v349236 K x O ⊆ O' → a ∈ O') → a ∈ v349236 K x O

def w194591 : Prop := w452380 fun _ n K R _ _ _ x D O => ∀ (N' r : ℕ) (x' : Fin N' → R) (ψ : Fin r → R) u u',
  w363542 K n x' ψ → w449565 x D O u → (∀ j, u' j ∈ v349236 K x' O) → O.valuation (w707046 D u') ≤ O.valuation (w707046 D u)

def w655487 : Prop := ∀ (N n r r' : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (x x' : Fin N → R)
  (ψ : Fin r → R) (ψ' : Fin r' → R), w473805 (K := K) n x → w473805 (K := K) n x' → w363542 K n x ψ → w363542 K n x' ψ' →
  w590309 K x' ψ' → ∀ O, Over K O → v349236 K x' O ⊆ v349236 K x O

def w324492 : Prop := ∀ (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (O : ValuationSubring R)
  (z w u : Fin 2 → R) (D : Fin 2 → Derivation K R R), w803620.w387038 z D → w803620.w220459 K O w 0 → w803620.w369767 O (w 0) →
  (∀ j, u j ∈ O ∧ ∃ P : Polynomial K, P ≠ 0 ∧ O.valuation (Polynomial.aeval (u j) P) < 1) →
    O.valuation (w707046 D u) < O.valuation (w707046 D w)

def w464498 : Prop := ∀ (N : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (B : Subalgebra K R) [IsFractionRing B R]
  (O : ValuationSubring R) (y : Fin N → R), w557413 B O → (∀ a : R, (∀ O' : ValuationSubring R, (B : Set R) ⊆ O' → a ∈ O') →
    a ∈ B) → (∀ j, y j ∈ O) → (∀ O' : ValuationSubring R, w557413 B O' → (∀ j, y j ∈ O') → ∀ j, ∃ P : Polynomial B,
      P.Monic ∧ O'.valuation (Polynomial.aeval (y j) P) < 1) → ∀ j, y j ∈ B

def w873875 : Prop := ∀ (N r : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (x x' : Fin N → R)
  (ψ' : Fin r → R), w473805 (K := K) 2 x → w473805 (K := K) 2 x' → w363542 K 2 x' ψ' →
    ∀ O, Over K O → v349236 K x' O ⊆ v349236 K x O

def w310076 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (v288669 N K)),
  w329193 n d I → w692003 n d I

def w147839 : Prop := ∀ (N : ℕ) (K : Type) [Field K] (𝓘 : Set (Ideal (v288669 N K))) (T : Finset (Ideal (v288669 N K))),
  (∀ I ∈ 𝓘, ∃ J ∈ T, v405209 K I J) → ∃ T' : Finset (Ideal (v288669 N K)), T'.card ≤ T.card ∧ ∀ I ∈ 𝓘, ∃ J ∈ T', J ∈ 𝓘 ∧
    ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x x' : Fin N → R), w199692 I x ∧ w199692 J x'

structure w369354 : Prop extends D.w211197 where
  w192397 : w077298
  w716370 : w770112

structure w177677 : Prop where
  w045861 : w369354 → w454377
  chartAt : w369354 → w454377 → w549447
  w617139 : w369354 → w454377 → w549447 → w194591
  w327172 : w369354 → w454377 → w549447 → w194591 → w655487
  w211600 : w369354 → w324492
  w393593 : w369354 → w464498
  w770324 : w369354 → w454377 → w549447 → w194591 → w324492 → w464498 → w873875
  w367024 : w369354 → w454377 → w310076
  pick : w369354 → w147839
  inst : w369354 → w454377 → w549447 → w124916.v338195

theorem w366866 (a : w655487) (s : w873875) (g : w310076) {N n d : ℕ} {K : Type} [Field K] [CharZero K] :
    (∀ I : Ideal (v288669 N K), w833705 n d I → w692003 n d I) ∧ ∀ (I J : Ideal (v288669 N K)) (R : Type) [Field R] [Algebra K R]
      (x x' : Fin N → R), w833705 n d I → w833705 n d J → w199692 I x → w199692 J x' → w590309 K x x' := by
  have gen : ∀ I : Ideal (v288669 N K), w833705 n d I → w692003 n d I := fun I h => h.elim (g N n d K I) fun h => h.1 ▸ h.2.1
  have fr : ∀ (I : Ideal (v288669 N K)) (R : Type) [Field R] [Algebra K R] (x : Fin N → R), w833705 n d I → w199692 I x →
      ∃ (r : ℕ) (ψ : Fin r → R), w363542 K n x ψ := fun I R _ _ x h f =>
    h.elim (fun h => (h.2.2 R x f).imp fun _ => Exists.imp fun _ k => k.1) fun h => h.1 ▸ h.2.2 R x f
  have le : ∀ (I J : Ideal (v288669 N K)) (R : Type) [Field R] [Algebra K R] (x x' : Fin N → R), w833705 n d I → w833705 n d J →
      w199692 I x → w199692 J x' → ∀ O, Over K O → v349236 K x' O ⊆ v349236 K x O := by
    intro I J R _ _ x x' h h' f f'
    have v : w473805 (K := K) n x := ⟨d, I, (gen I h).1, (gen I h).2.1, f⟩
    have v' : w473805 (K := K) n x' := ⟨d, J, (gen J h').1, (gen J h').2.1, f'⟩
    obtain ⟨r, ψ, k⟩ := fr I R x h f
    rcases h' with h' | ⟨rfl, h'⟩
    · obtain ⟨r', ψ', k', e⟩ := h'.2.2 R x' f'
      exact a N n r r' K R x x' ψ ψ' v v' k k' e
    · obtain ⟨r', ψ', k'⟩ := h'.2 R x' f'
      exact s N r' K R x x' ψ' v v' k'
  exact ⟨gen, fun I J R _ _ x x' h h' f f' O o => (le J I R x' x h' h f' f O o).antisymm (le I J R x x' h h' f f' O o)⟩

theorem w846923 (o : w369354) (q : w177677) : (w335229.w206673 → v028199) ∧ (w967190.w206673 → w730643) := by
  have w284171 := q.w045861 o
  have w361986 := q.chartAt o w284171
  have w440055 := q.w617139 o w284171 w361986
  have w921023 := q.w327172 o w284171 w361986 w440055
  have w182742 := q.w211600 o
  have w266355 := q.w393593 o
  have w061074 := q.w770324 o w284171 w361986 w440055 w182742 w266355
  have w146380 := q.w367024 o w284171
  have w943622 := q.pick o
  refine ⟨Exists.imp fun G t => ⟨t.1, fun N n d K _ _ S => ?_⟩, fun t N n d K _ _ T fg => ?_⟩
  all_goals obtain ⟨gen, iso⟩ := w366866 w921023 w061074 w146380 (N := N) (n := n) (d := d) (K := K)
  · obtain ⟨T, c, h⟩ := (t.2 N n d K S _ rfl).2
    obtain ⟨T', c', h'⟩ := w943622 N K {I | w833705 n d I ∧ w774226 n S I} T fun I k => h I (gen I k.1) k.2
    refine ⟨T', (Nat.cast_le.2 c').trans c, fun I a b => ?_⟩
    obtain ⟨J, m, k, R, _, _, x, x', f, f'⟩ := h' I ⟨a, b⟩
    exact ⟨J, m, R, _, _, x, x', f, f', iso I J R x x' a k.1 f f'⟩
  · obtain ⟨s, h⟩ := t N n d K T fg
    obtain ⟨T', -, h'⟩ := w943622 N K {I | w833705 n d I ∧ ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) →
      w403748.w856574 n O I} s fun I k => h I ⟨(gen I k.1).1, (gen I k.1).2.1, (gen I k.1).2.2, k.2⟩
    refine ⟨T', fun I a b => ?_⟩
    obtain ⟨J, m, k, R, _, _, x, x', f, f'⟩ := h' I ⟨a, b⟩
    exact ⟨J, m, R, _, _, x, x', f, f', iso I J R x x' a k.1 f f'⟩

end w675311.G
