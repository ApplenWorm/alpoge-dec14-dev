import P.M43977
import P.M88464

set_option autoImplicit false
noncomputable section
namespace w803620.w110002
open IntermediateField GT w955610 w740347.w196953.J Submodule Set Filter Module
open Fintype (card)
open w848704 (w687479)
section
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K}
def H (n m : ℕ) : Prop := w046856 fun k K _ _ _ => ∀ [Algebra w687479 k], v021549 w687479 k → v775441 k K → Algebra.trdeg k K = n → w909576 k K → v080436 k K m
theorem w651658 (sub : w456900) (w075181 : w230998) (tow : w111595) [CharZero k] [IsScalarTower k F K] [Algebra w687479 k] (q : v021549 w687479 k) {z : σ → K} (f : w387038 z D)
    (w320304 : v775441 k K) (gt : w909576 k K) (g : v775441 F K) {d μ m : ℕ} (m0 : 0 < m) (h : H d m) (e : Algebra.trdeg F K = d) (B : w720778 F D μ) :
    v080436 k K (2 * μ + 2) ∨ w829584 F D d ((2 * μ + 2) * m * d + 1) := by
  obtain ⟨w, w579066, N, w314287, w502155, B⟩ := B
  letI : Algebra w687479 F := ((algebraMap k F).comp (algebraMap w687479 k)).toAlgebra
  haveI : IsScalarTower w687479 k F := .of_algebraMap_eq fun _ => rfl
  have := w684624 k F
  have T := tow k F K q f.fg w320304 σ z D (2 * μ + 1) w f w579066 (w570544 (((w075181 k F K _ N).2 B).1 (2 * μ + 1) _ (by nlinarith)) (w981738 _ _))
  rcases d.eq_zero_or_pos with rfl | d0
  · refine .inl (T.1 fun x => ?_)
    have : Algebra.IsAlgebraic F K := trdeg_eq_zero_iff.1 (by simpa using e)
    exact IntermediateField.mem_bot.1 (g x (this.isAlgebraic x))
  · have w983202 : w909576 F K := sub k F K K (.id k K) gt (v021549.top F f.fg)
      ⟨fun x => isAlgebraic_algebraMap (⟨x, subset_adjoin F _ ⟨x, rfl⟩⟩ : adjoin F (range (AlgHom.id k K)))⟩
    obtain ⟨u, hu⟩ := T.2 gt m m0 d (h F K (q.trans (w219949 B)) g e w983202) e
    refine .inr ⟨_, w * (u + 1), by positivity, ?_, lt_of_lt_of_le ?_ (hu (d * (u + 1)))⟩
    · have : u ≤ w * (u + 1) := by nlinarith
      calc _ = (2 * μ + 2) * m * d * (w * (u + 1)) + u := by ring
        _ ≤ (2 * μ + 2) * m * d * (w * (u + 1)) + w * (u + 1) := Nat.add_le_add_left this _
        _ = _ := by ring
    · rw [mul_left_comm]
      exact (Nat.pow_lt_pow_left (Nat.lt_succ_self _) d0.ne').trans_le (v157470 _ _)
end
theorem w842031 (sub : w456900) (box : w826593) (w075181 : w230998) (w761743 : w942037) (tow : w111595) (n m : ℕ) (m0 : 0 < m) (h : ∀ d < n, H d m) (s : ℕ) :
    ∃ C, ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Algebra w687479 k] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), v021549 w687479 k → w387038 z D → v775441 k K → w909576 k K →
    v775441 F K → ∀ d < s, d ≤ n → Algebra.trdeg F K = (d : ℕ) → ∀ μ > 0, w720778 F D μ → w829584 F D d μ → ∃ l > 0, l ≤ C * μ ∧ v080436 k K l := by
  obtain ⟨c, hc⟩ := w586911 box w075181 w761743 n
  induction s with
  | zero => exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d p => absurd p d.not_lt_zero⟩
  | succ s ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨a, ha⟩ : ∃ a, a = 1 + 2 * c := ⟨_, rfl⟩
    refine ⟨2 * a + 2 + C * ((2 * a + 2) * m * n + 1 + a), fun k F K σ _ _ _ _ _ _ _ _ _ _ _ z D q f w320304 gt g d w398810 w807418 e μ w310890 B L => ?_⟩
    obtain ⟨E, w349106, ⟨d', w396367, e'⟩, B'⟩ := hc k F K σ z D f gt g d μ w807418 e B L
    haveI : IsScalarTower k E K := .of_algebraMap_eq fun _ => rfl
    replace B' : w720778 E D (a * μ) := B'.mono (by subst ha; nlinarith)
    have p : 2 * (a * μ) + 2 ≤ (2 * a + 2) * μ := by nlinarith
    rcases w651658 sub w075181 tow q f w320304 gt w349106 m0 (h d' (by omega)) e' B' with r | r
    · exact ⟨_, by positivity, p.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)), r⟩
    · obtain ⟨l, w702372, t, r⟩ := hC k E K σ z D q f w320304 gt w349106 d' (by omega) (by omega) e' (((2 * a + 2) * m * n + 1 + a) * μ) (by positivity)
        (B'.mono (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) (r.mono (by
          have : d' ≤ n := by omega
          have y : 1 ≤ μ + a * μ := lt_of_lt_of_le w310890 (Nat.le_add_right _ _)
          exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right m p) this) y).trans_eq (by ring)))
      exact ⟨l, w702372, t.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), r⟩
theorem w445910 : w803620.w928244 := fun w676138 sub box w075181 w761743 tow w448229 w441847 n => by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, ∀ d < n, H d m := by
    choose! M M0 hM using ih
    have p := Finset.prod_pos fun d (h : d ∈ Finset.range n) => M0 d (Finset.mem_range.1 h)
    exact ⟨_, p, fun d h k K _ _ _ _ _ a b c e => w584089 w761743 (hM d h k K a b c e) (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 h)) p⟩
  obtain ⟨C, hC⟩ := w842031 sub box w075181 w761743 tow n m m0 hm (n + 1)
  obtain ⟨t, ht'⟩ : ∃ t, t = 2 * (C + 1) * ((n + 1) * (n + 3)) := ⟨_, rfl⟩
  have t0 : 0 < t := by subst ht'; positivity
  obtain ⟨m₁, m1, h₁⟩ := w441847 n ((n + 1) * t ^ n)
  have pos : 0 < m₁ * (2 * C).factorial := by positivity
  refine ⟨_, pos, fun k K _ _ _ _ _ q g e gt => ?_⟩
  have ex : ∃ l, 0 < l ∧ v080436 k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (w676138 k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (w761743 k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (w761743 k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨w702372, lv⟩, w544947⟩ : ∃ l, (0 < l ∧ v080436 k K l) ∧ ∀ l', 0 < l' ∧ v080436 k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  obtain ⟨σ, _, _, z, D, f, u, u0, hu⟩ := id lv
  have hc : card σ = n := by
    have := f.tb.cardinalMk_eq_trdeg
    rw [e, Cardinal.mk_fintype] at this
    exact_mod_cast this
  have := f.fin
  obtain ⟨r, hr, s, hs, s0, top⟩ := v418731 _ (w448229 k K f.fg σ z D f q l u u0 hu)
  rw [hc] at hr hs
  have a : u ∈ w392597 D l := w106561.2 fun O o => (hu O o).mono (inv_le_one_of_one_le₀ (w017923 _ _))
  have b : ∀ i, z i * u ∈ w392597 D l := fun i => w106561.2 fun O o => (hu O o).smul (mul_inv_le_one_of_le₀ (w647261 _ _ i) (w414510 _ _).le)
  let ε := (Fintype.equivFinOfCardEq hc).symm
  rcases w361913 (Fin.cons (r / s) (z ∘ ε) : Fin (n + 1) → K) _ _ (w761743 k K f.fg σ z D f _).1 (t ^ n) _ (mul_ne_zero u0 s0) (w053351 a hs) (fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, mul_assoc u, mul_div_cancel₀ _ s0]
      exact w053351 a hr
    · rw [Fin.cons_succ, mul_comm (u * s), ← mul_assoc]
      exact w053351 (b _) hs) (w981738 _ _) with p | p <;> rw [Fintype.card_fin] at p
  · have v := Nat.lt_mul_div_succ l (show 0 < 2 * (C + 1) by positivity)
    have v' := Nat.mul_div_le l (2 * (C + 1))
    generalize l / (2 * (C + 1)) = Q at v v'
    obtain ⟨l', p0, p1, p2⟩ := hC k k K σ z D q f g gt g n n.lt_succ_self le_rfl e (Q + 1) Q.succ_pos
      ⟨l, w702372, l, w702372, Nat.le_mul_of_pos_left _ Q.succ_pos, (w075181 k k K _ l).1 fun h => u0 (by simpa [h] using a)⟩
      ⟨(n + 1) * t ^ n * (l + ((n + 1) * l + 1)), t ^ (n + 1), by positivity, by
        have y : l + ((n + 1) * l + 1) ≤ (n + 3) * l := by nlinarith
        calc _ ≤ (n + 1) * t ^ n * ((n + 3) * (2 * (C + 1) * (Q + 1))) := by gcongr; exact y.trans (by gcongr)
          _ = (Q + 1) * (t ^ n * (2 * (C + 1) * ((n + 1) * (n + 3)))) := by ring
          _ = _ := by rw [← ht', ← _root_.pow_succ], by
        rw [v857391, span_eq, ← pow_mul, mul_comm (n + 1) n, pow_mul]
        exact (Nat.pow_lt_pow_left (Nat.lt_succ_self _) n.succ_ne_zero).trans_le p⟩
    have := (w544947 l' ⟨p0, p2⟩).trans p1
    exact w584089 w761743 lv ((Nat.dvd_factorial w702372 (by nlinarith)).mul_left _) pos
  · refine w584089 w761743 (h₁ k K _ ?_ e g p gt) (dvd_mul_right _ _) pos
    rw [Fin.range_cons, ε.surjective.range_comp, ← union_singleton, ← adjoin_adjoin_left, top]
    rfl
end w803620.w110002
