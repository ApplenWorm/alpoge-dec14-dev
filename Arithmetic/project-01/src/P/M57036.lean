import P.M76984
import P.M63441
import P.M91512
import P.M85051
import P.M58439
import P.M81029
import P.M15713
import P.M11618

noncomputable section

open MvPolynomial NumberField Module w341306 w341306.w618655 w675311.E w675311.E.w009958
open Filter hiding map

namespace w675311.K.w900565

def w282952 (D : w704127) (k E : ℕ) : Prop := 0 < D.a ∧ True → D.w207321 k → w837877 (w536605 D.y) (D.N - (D.n + 1)) D.e (w258717 D.G) →
  ∃ p ≤ k, ∃ τ : Fin p → ℂ, w138718 E k D.y τ ∧ w492574 k (w258717 D.G) D.y τ

def w165544 : Prop := w662380 fun _ c _ N n d _ _ K _ _ F => True → ∀ M : ℕ, 0 < M →
  (w932892 M fun O => w966096 (N - (n + 1)) d O F) → w216535 (c * finrank ℚ K) (w236842 c (finrank ℚ K) (M * |(discr K : ℝ)|)) F

theorem w042391 (o : v119115) (e : w990209) (w648733 : w783066) : w563437 → E.w063965 → w123246 → w181619 → w429736 w282952 → w165544 := by
  rintro gi ⟨c1, h1, H1⟩ ⟨cm, hm, w954675⟩ ⟨E, pE, w915672, h3, w478572⟩ fd
  obtain ⟨c2, h2, H2⟩ := fd (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.w382273 _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.w382273 _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have w144888 : Computable fun σ => σ + c2 (σ + c1 σ + c1 σ) := ad i0 (h2.comp (ad (ad i0 h1) h1))
  have w333408 : Computable fun u => cm u * (1 + 1) + ((w915672 u + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 :=
    ad (ad (mu hm (cs _)) (ad (ad (mu (ad h3 (cs 1)) (cs _)) (ad (ad ((e.w382273 _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)
  refine ⟨_, w333408.comp w144888, fun σ s N n d a b K _ _ F sz a0 g w277002 M M0 w113447 => ?_⟩
  obtain ⟨H, H0, hH⟩ := w009958.w641148 o.w988942 F
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH w113447
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, w659517, w327731, ap, gc'⟩ := w996675 o w648733 gi g φ y gc
  obtain ⟨k, w044747, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (w327731 j).trans (by omega)⟩
  obtain ⟨p, w794211, τ', w249014, mv⟩ := P ⟨a0, w277002⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, w943545⟩ := ((e.transfer _ K ℂ φ (E k) k p y).2 τ').1 w249014
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c2 (σ + c1 σ + c1 σ) := ⟨_, rfl⟩
  have ht := w478572 u k p _ _ K y τ (by omega) w794211 (Nat.mul_pos M0 d.factorial_pos) w943545 fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have w778853 : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  simp only [← hu]
  exact w262274 (Nat.mul_le_mul_right _ (by omega)) ((e.w848280 (cm u) _ _ _ 1 _ 1 r1 w778853).2.2.2.2.2.2.1 (one_mul _).ge).1
    (w954675 u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (w778853.trans (e.w848280 _ 0 _ 0 0 _ 1 r1 w778853).1) (w659517 ▸ mv) fun i =>
      w865756 ((Real.exp_le_exp.2 (ht i)).trans (w009958.up e.w848280 (w915672 u) r1 M0 D1 (u := u) (by omega))) (o.w988942 K _).1)


theorem w729032 : v119115 → w990209 → w639657 → w165544 → w929838 → E.w370456 fun _ _ _ => True := by
  rintro - e ⟨c₁, k₁, h₁⟩ ⟨c₂, k₂, h₂⟩ ⟨c₃, k₃, h₃⟩
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.w382273 _ _).2 a b).1
  have mu : ∀ {f : ℕ → ℕ}, Computable f → Computable fun σ => f σ * (1 + 1) := fun a => ((e.w382273 _ _).2 a (.const _)).2.1
  have ke := ad (ad (mu k₂) (ad (ad k₁ k₁) (.const 1))) (.const 1)
  refine ⟨_, ad (ad (mu (k₃.comp (ad .id k₂))) (ad (ad ke ke) (.const 1))) (.const 1), fun σ s N n d a b K _ _ F l a0 g w277002 M M0 o => ?_⟩
  obtain ⟨p, f⟩ := h₁ σ s N n d a b K F l a0 g
  have r : 1 ≤ finrank ℚ K := finrank_pos
  have D : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have X : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (by exact_mod_cast M0) D
  have X' : (1 : ℝ) ≤ (M * c₁ σ : ℕ) * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos M0 p) D
  have st : ∀ (c c' : ℕ) (H : ℝ), 1 ≤ H → H ≤ w236842 c' (finrank ℚ K) (M * |(discr K : ℝ)|) →
      w236842 c (finrank ℚ K) (M * |(discr K : ℝ)| * H) ≤ w236842 (c * (1 + 1) + (c' + c' + 1) + 1) (finrank ℚ K) (M * |(discr K : ℝ)|) := fun c c' H H1 h => by
    have t := (e.w848280 c' c' _ 0 0 _ 0 r X).1
    exact ((e.w848280 c c _ _ 0 _ _ r (one_le_mul_of_one_le_of_one_le X H1)).2.2.1 le_rfl le_rfl ((mul_le_mul t h (by linarith) (by linarith)).trans
      (e.w848280 c' c' _ 0 0 _ 0 r X).2.2.2.1)).trans ((e.w848280 c _ _ _ 1 _ 0 r X).2.2.2.2.2.2.1 (one_mul _).ge).1
  obtain ⟨L, i₁, i₂, i₃, u, hL, hu⟩ := h₂ σ s N n d a b K F l a0 g w277002 (M * c₁ σ) (Nat.mul_pos M0 p) fun O v => by
    rw [Nat.cast_mul, map_mul] at v
    have m := (O.valuation_le_one_iff _).2 (natCast_mem O M)
    have m' := (O.valuation_le_one_iff _).2 (natCast_mem O (c₁ σ))
    exact f O (m'.antisymm (v.ge.trans (mul_le_of_le_one_left' m))) (o O (m.antisymm (v.ge.trans (mul_le_of_le_one_right' m'))))
  have H1 := X'.trans (e.w848280 (c₂ σ) 0 _ 0 0 _ 0 r X').1
  obtain ⟨w, hw⟩ := h₃ (σ + c₂ σ) s N n d a b K F (l.trans (Nat.le_add_right _ _)) a0 g M _ M0 H1 o
    ⟨L, i₁, i₂, i₃, u, hL.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), hu⟩
  refine ⟨w, fun α => ⟨(hw α).1, fun ι => ((hw α).2 ι).trans (st _ _ _ H1 ?_)⟩⟩
  rw [Nat.cast_mul, mul_right_comm]
  exact st _ _ _ (by exact_mod_cast p) (e.w848280 0 0 _ 0 _ _ 0 r X).2.1

open w419881.w351627 w341306.w618655.w935852 in
theorem w590779 (f : w806945) (ge : w833130) (go : w998480) (w097175 : w589933) : w119500 w282952 :=
  w327557.v233583 f.tow032377 ge go w097175 (fun _ => True) (fun _ _ h => v694194 (w968726 f.tow032377 h h) fun _ => by simp)
    (fun _ _ E k y τ => w138718 E k y τ) fun Γ _ E b p y τ hT => f.w610128 Γ _ (w616670 f.tow032377 hT) E b p y τ

theorem all (o : v119115) (e : w990209) (gi : w563437) (w648733 : w783066) (fg : w210419) (fib : w230302) (w589363 : w446166) :
    E.v875870 w282952 := by
  intro D
  rcases D.b.eq_zero_or_pos with w277002 | w277002
  · exact (w218605 o e gi w648733 fg D).imp fun _ h E a => h E ⟨a.1, w277002⟩
  by_cases h : ∀ e, v090508 D.n D.d D.a D.b e D.G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ g => (hk (g k le_rfl)).elim⟩
  by_cases c : (0 < D.a ∧ True) ∧ w837877 (w536605 D.y) (D.N - (D.n + 1)) D.e (w258717 D.G)
  swap
  · exact ⟨0, fun _ a _ b => (c ⟨a, b⟩).elim⟩
  obtain ⟨K, _, _, _, z, F, w445233, top, w772004, w281695, mod⟩ := w261240.v105279 o gi w648733 D h c.2
  obtain ⟨p, m', τ, π, g, w465623, w837908, ga, w785716⟩ := fib _ _ _ _ _ _ K F {Set.range z} c.1.1 w277002 w281695 (Set.finite_singleton _)
    fun T q O _ l => mod O (Set.mem_singleton_iff.1 q ▸ l)
  obtain ⟨m, f, w085608, fr⟩ := w589363 K p m' _ τ π (IntermediateField.fg_def.2 ⟨_, Set.finite_range z, top⟩)
    (Set.finite_singleton _) (fun T q => by rw [q]; exact ⟨Set.finite_range z, top⟩) w465623 w837908 w785716
  obtain ⟨k, l, u, v⟩ := ((eventually_ge_atTop p).and ((fg.2.2.2 _ K p m z τ f top w465623 w085608 fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q).and
      (w261240.w727026 o e.sized top ga))).exists
  refine ⟨k, fun E _ _ _ => ⟨p, l, algebraMap K ℂ ∘ τ, ?_⟩⟩
  rw [w445233, w772004]
  exact ⟨((e.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, u E⟩, v⟩

theorem w067306 (k : w087046) (cm : w552825) (cn : E.w450467) (up : W.w177987) (la : W.v602443) (w173738 : F.w818322)
    (sz : E.w675044 fun _ _ _ => True) : w600454.v849713 := by
  obtain ⟨c, hc, h⟩ := w114505.w694196 cn sz
  obtain ⟨U, hU, h'⟩ := W.w460001.w694196 up
  obtain ⟨g, x, m, l⟩ := cm (fun σ => c σ + (2 * σ * σ + 4)) ((k _ _).2 hc ((k _ _).2 ((k _ _).2
    ((k _ _).2 (Computable.const 2) Computable.id).2.1 Computable.id).2.1 (Computable.const 4)).1).1
  exact ⟨fun σ => g (σ + U σ) + U σ, ((k _ _).2 (x.comp ((k _ _).2 Computable.id hU).1) hU).1, fun a b a0 =>
    F.w927771 la w173738 (h' a b _ _ (h a b (fun N d _ => N + d + a + b) _ a0 fun N d r => ⟨le_rfl, trivial, le_rfl⟩)
      fun N d r r1 => ⟨N + d + a + b, by omega, le_add_self.trans (Nat.lt_pow_self (by omega)).le,
        Nat.pow_le_pow_right (by omega) (((l _).trans (m (by omega))).trans le_self_add)⟩)⟩

theorem w873863 (o : v119115) (e : w990209) (f : w806945) (q : E.w225322) (w894745 : w508020) (w031805 : w675311.v876945) (w579420 : w236131)
    (fg : w210419) (fib : w230302) (w589363 : w446166) (ch : w181619) (up : W.w177987) (la : W.v602443) (w173738 : F.w818322) :
    w600454.v849713 :=
  have w212555 := q.w569898 o e
  have w874114 := q.w263615 o e
  have w629732 := q.conductor o e w212555 w874114
  have w855251 := q.level o e w629732
  have w758453 := q.w029661 o e
  have w792855 := q.w146747 o e
  have w941936 := q.w663973 o e
  have w851232 := q.w943157 o e w894745 w855251 w758453 w792855 w941936
  have w123955 := q.w749904 o e w212555
  have w247125 := q.w822915 o e
  have w009025 := q.w651538 o e
  have w484334 := q.w631481 o e
  have w061432 := q.w282105 f
  have w794106 := q.w076596 f
  have w806631 := q.w769725 f w794106
  have w654916 := q.w066108 f w061432 w794106
  have w238215 := q.w230339 f w061432 w794106
  have w310020 := q.w270825 f w061432 w794106 w806631 w654916 w238215
  have w220664 := q.w432040 f w061432 w794106 w806631
  have w357072 := q.w437400 f w061432 w794106
  have w814835 := q.w726090 f w061432 w794106 w806631
  have w829692 := q.search f
  have w997640 := q.w281354 f w061432 w794106 w806631
  have w311941 := q.w436693 f w061432 w794106 w310020 w357072
  have w385348 := q.w059086 o e
  have w494435 := q.w207226 o e w851232 w484334
  have w587259 := w829692 _ w997640 w385348
  have w842084 := w829692 _ w311941 w494435
  have w277107 := q.w144808 o e
  have w071609 := q.w277308 o e w277107
  have w374813 := q.w623496 o e
  have w618260 := q.w199142 o e w123955 w071609 w374813
  have w275231 := q.w654673 o e
  have w766732 := q.w509528 o e w031805
  have w451789 := q.w952496 o e w579420 w766732
  have w166838 := q.w660811 o e w587259
  have w669100 := q.w653796 o e w851232 w842084
  have w700300 := q.w122987 o e w009025 w669100
  have w368582 := q.w042946 o e
  have w202376 := q.w572499 o e w166838 w700300 w368582
  have w689653 := q.w115545 o e
  have w345146 := q.w944089 o e w689653
  have w620746 := q.w190353 o e
  w067306 e.w382273 (q.w464664 o e) w620746 up la w173738 (w345146 _ (fun _ _ => monotone_const) (w729032 o e w451789
    (w042391 o e w247125 w851232 w618260 w275231 ch (w829692 _ (w590779 f w310020 w220664 w814835)
      (all o e w851232 w247125 fg fib w589363))) w202376))

end w675311.K.w900565
