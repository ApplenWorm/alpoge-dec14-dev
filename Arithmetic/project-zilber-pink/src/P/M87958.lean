import P.M57783
import P.M03019
set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w339835
open MvPowerSeries w581521.w397618 w581521.v169275 w581521.v974137.T
open w581521.w397618.w534253 hiding X ext

variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem w057683 (h : w274932 P) (k : ∀ p V, P p V → Q p V) : w274932 Q := h.imp fun _ h => ⟨h.1, fun p a b V c => k p V (h.2 p a b V c)⟩
theorem w699500 (k : ∀ p V, P p V) : w274932 P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem w096598 {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, w274932 (P i)) : w274932 fun p V => ∀ i, P i p V := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p u v V l i =>
    b i p u (fun d => v (d.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) V l⟩
theorem w488790 (h : w274932 P) (k : w274932 Q) : w274932 fun p V => P p V ∧ Q p V :=
  let ⟨N, a, b⟩ := h
  let ⟨M, c, d⟩ := k
  ⟨N * M, mul_pos a c, fun p u v V l => ⟨b p u (fun e => v (e.mul_right _)) V l, d p u (fun e => v (e.mul_left _)) V l⟩⟩
variable {T T₁ : w534253} (m : T.w558391) {f : T.R}
theorem w536034 (S : ValuationSubring ℂ → Subring T.R) (c : ∀ c : w340002, w274932 fun _ V => algebraMap w340002 T.R c ∈ S V) (z : ∀ V i, m.z i ∈ S V)
    (h : f ∈ T.v062926 m.Γ) : w274932 fun _ V => f ∈ S V := by
  refine Algebra.adjoin_induction (p := fun f _ => w274932 fun _ V => f ∈ S V) ?_ c (fun _ _ _ _ a b => w057683 (w488790 a b) fun _ _ k =>
    add_mem k.1 k.2) (fun _ _ _ _ a b => w057683 (w488790 a b) fun _ _ k => mul_mem k.1 k.2) ((m.full f).1 h)
  rintro _ ⟨i, rfl⟩
  exact w699500 fun _ V => z V i
theorem w158012 (f : T.R) : w274932 fun _ V => f ∈ m.B V ⊥ := by
  obtain ⟨P, a, b, c⟩ := m.v294300 f
  refine w057683 (w096598 fun n : P.support => w536034 m (m.A · ⊤) (fun c => w057683 (den (mem_algebraicClosure_iff.1 c.2)) fun _ _ => m.w320738)
    (fun V => m.w643224 V) (c n).1) fun _ V k => m.w708764.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, w568820 _ a (fun n => ?_) b⟩
  by_cases e : n ∈ P.support
  · exact k ⟨n, e⟩
  · rw [Polynomial.notMem_support_iff.1 e]; exact zero_mem _
theorem w488643 (L : w779333 T T₁) {a y} {t : ℂˣ} (h : t.1 = L.s a y) (f : T.R) : T₁.ev y (L.lam a f) = T.ev (t • L.l y) f := by
  obtain ⟨N, g, d, rfl⟩ := T.w779923 f
  simp only [map_sum]
  exact Finset.sum_congr rfl fun j _ => ((L.ev.2 a j _ (d j)).2 y).trans (h ▸ (d j t _).symm)

theorem w883369 (w582664 : w456900) : w792789 := by
  refine fun T T₁ m m₁ L => ⟨?_, fun V p x I τ a y t τ₁ G k h e c0 f c => ?_⟩
  swap
  · obtain ⟨d, hd, u⟩ := k.2.1
    have c1 : ∀ f, constantCoeff ((τ₁.comp (L.lam a)) f) = T.ev x f := fun f => (c0 _).trans (e ▸ w488643 L h f)
    refine (congrArg _ (w582664 T m V p G d hd x I τ (fun e => by simp [e] at u) k.2.2 _ _ c1 f)).trans ?_
    rw [w069834 fun b => by rw [map_sub, c1, constantCoeff_C, sub_self]]
    simp only [map_sub, w725199, sub_zero]; rfl
  let u (i : Fin L.N × m.χ) := L.lam i.1 (m.v454453 i.2)
  obtain ⟨A, l, fx⟩ := m₁.w668241 u
  choose N r e using fun c : m₁.χ => show ∃ N : ℕ, ∃ r : _ → T₁.R, ∑ i, r i * u i = (m₁.v454453 c * 1) ^ N from
    (m₁.w570589 l.op (.range u) (Set.range_subset_iff.2 fx) (fun _ _ => map_one _) (fun y h => by
      obtain ⟨a, n⟩ := L.w511153 y
      obtain ⟨c, k, z⟩ := ((m.w715738 _).1 ⟨Units.mk0 _ n • L.l y, rfl⟩).1
      exact absurd ((w488643 L rfl _).symm.trans (h _ ⟨(a, ⟨c, k⟩), rfl⟩))
        ((m.w168800 (T.ev (Units.mk0 _ n • L.l y) : T.R →+* ℂ)).2 z)) c.2).imp fun _ => Ideal.mem_span_range_iff_exists_fun.1
  refine w057683 (w488790 (w096598 fun i : _ × m.κ => w158012 m₁ (L.lam i.1 (m.z i.2))) (w096598 fun i : _ × _ => w158012 m₁ (r i.1 i.2))) fun _ V ⟨a, b⟩ => ?_
  have k : ∀ j, ∀ f ∈ m.A V ⊤, L.lam j f ∈ m₁.B V ⊥ := fun j => m.w349825 (S := (m₁.B V ⊥).comap (L.lam j : T.R →+* T₁.R))
    (fun c h => show L.lam j _ ∈ m₁.B V ⊥ from (L.lam j).commutes c ▸ m₁.w152723 bot_le (m₁.w320738 h)) fun i => a (j, i)
  refine ⟨fun j f h => m₁.w708764.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, isIntegral_trans (A := integralClosure (m₁.A V ⊤) T₁.R) _
    ((m.w708764.1 h).2.map_of_comp_eq (((L.lam j : T.R →+* T₁.R).comp (m.A V ⊤).subtype).codRestrict _ fun b => (m₁.w708764.1 (k j _ b.2)).2)
      (L.lam j : T.R →+* T₁.R) rfl)⟩, fun y h => ?_⟩
  obtain ⟨c, hc, v⟩ := h.2
  obtain ⟨i, w⟩ : ∃ i, V.valuation (T₁.ev y (u i)) = 1 := by
    by_contra! n
    have := V.valuation.map_sum_lt one_ne_zero fun i (_ : i ∈ Finset.univ) => w697145 V (w263381 h (b (⟨c, hc⟩, i)))
      (not_not.1 (mt (w626910 V (w263381 h (k _ _ (m.w583846 V _)))).2 (n i)))
    simp only [← map_mul (T₁.ev y), ← map_sum (T₁.ev y)] at this
    rw [e ⟨c, hc⟩, mul_one, map_pow, map_pow, v, one_pow] at this
    exact this.false
  have n : L.s i.1 y ≠ 0 := fun z => by
    rw [(L.ev.2 _ _ _ (m.w037928 _)).2, z, m.w872670.2 _ i.2.2, zero_pow m.w872670.1.ne', zero_mul, map_zero] at w
    exact zero_ne_one w
  exact ⟨i.1, .mk0 _ n, rfl, fun j => w488643 L (t := .mk0 _ n) rfl _ ▸ w263381 h (a (_, j)), _, i.2.2, w488643 L (t := .mk0 _ n) rfl _ ▸ w⟩

end w581521.w243304.w339835
