import P.M36181
import P.M12612
import P.M09462
import P.M67588

set_option autoImplicit false
namespace w837530.H.w542701
open MvPolynomial w399838 w399838.w060607
open w399838.K (w975141 o097893)

theorem w954871 {κ : Type} [Fintype κ] {R : ℕ} (b : 1 ≤ R) {q : Ideal (MvPolynomial κ ℂ)} (k : q = Ideal.span {f ∈ q | v071449 R f}) :
    w671894 R fun x : κ → ℂ => ∀ f ∈ q, eval x f = 0 := fun _ x _ x' u h => by
  obtain ⟨ι, j, e⟩ : ∃ ι : κ → v405338.ι ℂ (κ → ℂ), Function.Injective ι ∧ ∀ (a : κ → ℂ) f, ev a (rename ι f) = eval a f :=
    ⟨fun i => (i, ()), fun _ _ => congrArg Prod.fst, fun a f => eval_rename _ _ f⟩
  have : Ideal.span {f ∈ q | v071449 R f} ≤ RingHom.ker (eval x') := Ideal.span_le.2 fun f ⟨i, p⟩ => by
    have : ev x (rename ι f) = ev x (C 0) ↔ ev x' (rename ι f) = ev x' (C 0) := u _ _ (w100780 j p) (w907492 (w031921 b))
    rw [e, e, ev, ev, eval_C, eval_C] at this
    exact this.1 (h f i)
  exact fun f i => this (k.le i)
theorem w563259 (w001567 : K.w660895) {κ : Type} [Fintype κ] {R : ℕ} {S T : (κ → ℂ) → Prop} (b : w524132 R) (c : Fintype.card κ ≤ R) (d : w671894 R S) {q}
    (o : q ∈ (vanishingIdeal ℂ {x | S x}).minimalPrimes) (e : ∀ x, T x ↔ S x ∧ ∀ f ∈ q, eval x f = 0) : w671894 (A 9 R) T := by
  have k := ((w001567 Unit κ R (fun p => S p.2) () b (Nat.zero_le _) c fun _ _ _ _ u => d _ _ _ _ (w831394 u)).2 q (.inr o)).2 (·.elim)
  have l := w214441 9 R
  generalize A 9 R = R' at k l ⊢
  exact fun _ x _ x' u h => (e x').2 ⟨d _ _ _ _ (K.P.w318824 u l) ((e x).1 h).1, w954871 (le_trans (K.P.v224196 b) l) k _ _ _ _ u ((e x).1 h).2⟩
theorem v387518 (n1 : w810138.F.w966260) (w595371 : w810138.F.w738794) (w001567 : K.w660895) : w720146 := fun P κ _ X θ 𝒯 _ _ _ m b c y z d =>
  let ⟨_, o, e⟩ := w534536 n1 (w595371 P κ X θ 𝒯 m).1 y z
  w563259 w001567 b c d o e
theorem w221321 {ι : Type} [Fintype ι] {x : ι → ℂ} {R : ℕ} (b : w524132 R) (h : w056784.w574571 x R R) (i) : w123946 (A 9 R) (x i) := by
  obtain ⟨k, _, y, l, e, t⟩ := h
  have p : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  obtain ⟨n, n0, a, P, p0, p1, p2, w042049⟩ := small (x := y i) l ((Finset.single_le_sum (fun j _ => Height.zero_le_logHeight₁ (y j))
    (Finset.mem_univ i)).trans (((div_le_iff₀ p).1 t).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 l) R.cast_nonneg)))
  have g : w524132 (A 8 R) := b.trans (w214441 8 R)
  have u : w123946 (A 8 R) ((n : k) * y i) := ⟨P, p0, p1.trans (w214441 8 R), fun j => (p2 j).trans (Int.ofNat_le.2 (o097893 (w975141 b) _ 8)), w042049⟩
  have v : w123946 (A 8 R) ((n : ℤ) : k) := w511838 ((Nat.abs_cast n).trans_le (Int.ofNat_le.2 (a.trans (o097893 (w975141 b) _ 8)))) (le_trans (by decide) g)
  have w := w758391 (w722621 (w128281 v) u (le_trans (by decide) g)) ((w461592 g).trans_eq (w400815 1 8 R))
  rw [Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n0)] at w
  exact e i ▸ K.P.w174985 (algebraMap k ℂ) w

end w837530.H.w542701
