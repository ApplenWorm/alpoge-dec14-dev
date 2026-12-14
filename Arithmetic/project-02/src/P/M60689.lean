import P.M40967

noncomputable section
namespace w439130.v240138.w105062
open w563048.V IsLocalRing Polynomial IntermediateField Module w235297
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L]
  {W : ValuationSubring K} [H : v479324 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : v782116 L W} {V : v005280 L W}
  {m : ℕ} {Q : Fin m → v921748 K L} (ν : w984841 W f Q)

theorem v893965.v791575 {d : Derivation K L L} {C : w385141 K L} {O : Subring L} {l : L} (g : v893965 ν d C O l) (hd : d ≠ 0)
    (hb : b.1 ∈ w037300 W f) (e : b.v807956 f = O) : b.1.V.valuation (l / d f) = 1 := by
  obtain ⟨δ, -, D⟩ := w248158 hd hb
  exact b.1.w341591.1 (g.closed b hb e f δ D).1

theorem v893965.v455516 {d : Derivation K L L} {C : w385141 K L} {l η : L} {k : ℕ} (g : v893965 ν d C (b.v807956 f) l) (hd : d ≠ 0)
    (hb : b.1 ∈ w037300 W f) (hr : f ∈ b.ring) (hη : w153433 W d k (C + ∑ j, v749107 (Q j)) f η) :
    w883243 (b.v807956 f) (η / l ^ k) := by
  have w512593 : η ≠ 0 := fun i => by simpa [i] using hη.1 _ hb
  have n := div_ne_zero w512593 (pow_ne_zero k g.ne)
  have w456038 (b' : v782116 L W) (h1 : b'.1 ∈ w037300 W f) (h2 : b'.v807956 f = b.v807956 f) : b'.1.V.valuation (η / l ^ k) = 1 := by
    rw [← div_div_div_cancel_right₀ (pow_ne_zero k (w823926 hd ν.tr)), ← div_pow, map_div₀, map_pow, hη.1 _ h1,
      g.v791575 ν hd h1 h2, one_pow, div_one]
  have w475049 (P : v921748 K L) (e : v807956 W f (w404988 W P) = b.v807956 f) : P.1 (η / l ^ k) = 1 := by
    rw [P.w719894 n, w620740 _ w512593 (pow_ne_zero k g.ne), ← zpow_natCast, P.w674486, g.w630204 P e,
      hη.2 P (w325967 ν.tr e (w041859 ν.tr (w324472 b) hr w433468)).1, Finsupp.smul_apply, nsmul_eq_mul,
      mul_neg, sub_self, neg_zero, WithZero.exp_zero]
  have loc := H.h.locality K L W H.rat f ν.tr b.ring (w324472 b) (w675929 b f)
  exact ⟨n, loc _ (fun b' h1 h2 => v171196.1 (w456038 b' h1 h2).le) fun P e => (w475049 P e).le,
    loc _ (fun b' h1 h2 => v171196.1 (by rw [map_inv₀, w456038 b' h1 h2, inv_one])) fun P e => by
      rw [map_inv₀, w475049 P e, inv_one]⟩

variable {a : W} {G h p : K[X][Y]} (c : w955881 f z b a G h) {d : Derivation K L L}
include c ν

theorem v092244 {S : Set L} (hS : S.Finite) : ∃ h', w955881 f z b a G h' ∧
    ∀ x ∈ S, x ∈ b.v807956 f → x ∈ gen W.toSubring {f, z, (aevalAeval f z h')⁻¹} := by
  have : ∃ s ∈ gen W.toSubring {f, z}, b.ring.valuation s = 1 ∧
      ∀ x ∈ S, x ∈ b.v807956 f → s * x ∈ gen W.toSubring {f, z} := by
    induction S, hS using Set.Finite.induction_on with
    | empty => exact ⟨1, one_mem _, map_one _, by simp⟩
    | @insert y S _ _ ih =>
      obtain ⟨s, h1, h2, h3⟩ := ih
      by_cases i : y ∈ b.v807956 f
      · obtain ⟨t, w456038, w475049, w303567⟩ := clear ν c i
        refine ⟨s * t, mul_mem h1 w456038, by rw [map_mul, h2, w475049, one_mul], ?_⟩
        rintro x (rfl | hx) j
        · exact mul_assoc s t x ▸ mul_mem h1 w303567
        · exact mul_right_comm s x t ▸ mul_mem (h3 x hx j) w456038
      · refine ⟨s, h1, h2, ?_⟩
        rintro x (rfl | hx) j
        exacts [(i j).elim, h3 x hx j]
  obtain ⟨s, h1, h2, h3⟩ := this
  obtain ⟨p, hp, rfl⟩ := w491206 h1
  have c' : w955881 f z b a G (p * h) := ⟨c.tov209447, c.eqn, mul_mem hp c.hmem,
    by rw [map_mul, map_mul, h2, c.hunit, one_mul], fun x hx => by
      rw [map_mul, mul_assoc]; exact mul_mem h1 (c.denom x hx)⟩
  refine ⟨_, c', fun x i j => ?_⟩
  have := mul_mem (w551681 (s := {f, z, (aevalAeval f z (p * h))⁻¹}) (x := (aevalAeval f z (p * h))⁻¹) (by simp))
    (w095858 le_rfl (by simp [Set.insert_subset_iff]) (mul_mem (h3 x i j) (w510790 c.hmem)))
  rwa [mul_right_comm _ x, ← map_mul, inv_mul_cancel_left₀ c'.v164908] at this

theorem w284972 (T : ν.w021741) (hd : d ≠ 0) {w : L} (hw : w883243 (b.v807956 f) w) : ∃ h', w955881 f z b a G h' ∧
    (w667821 ν z b G h').w767388 W.toSubring Q ∧ w883243 ((w667821 ν z b G h').ring W.toSubring) w := by
  have (j : Fin m) : ∃ x, ν.w538610 j ≠ b → x ∈ b.v807956 f ∧ 1 < (Q j).1 x := by
    by_contra! i
    exact (i 0).1 (w233698 ν c.on (((H.h.w354023 K L W H.rat f ν.tr b.ring (w324472 b) (w675929 b f)).2.2.2 (Q j)
      fun x hx => (i x).2 hx).symm.trans (ν.centre j).symm))
  choose pole hp using this
  obtain ⟨h', c', k⟩ := v092244 ν c (S := ({w, w⁻¹} ∪ (fun p => (aevalAeval f z p)⁻¹) '' {v608009 G, derivative G, w494919 G}) ∪
    (Set.range pole ∪ Set.range fun j => (z - algebraMap K L ((Q j).ev z)) / (f - algebraMap K L ((Q j).ev f))))
    (Set.toFinite _)
  have unit {p} (hp : p ∈ w238084 W.toSubring) (i : p ∈ ({v608009 G, derivative G, w494919 G} : Set K[X][Y]))
      (u : b.ring.valuation (aevalAeval f z p) = 1) :
      w883243 (gen W.toSubring {f, z, (aevalAeval f z h')⁻¹}) (aevalAeval f z p) :=
    ⟨fun e => by simp [e] at u, c'.w234380 (w048846 c.mem (w510790 hp)),
      k _ (.inl (.inr ⟨p, i, rfl⟩)) (w866426 ν.tr (w324472 b) (c.w840370 ν.tr hp) u)⟩
  refine ⟨h', c', ⟨ν.tr, c.eqn.monic, c.eqn.degree, v485831 c.eqn, c.eqn.top,
    fun i j => ⟨w398948.1 c.eqn.mem i j, w398948.1 c'.hmem i j⟩, c'.v164908, ?_, fun j n => ?_, fun j e => ?_⟩,
    hw.1, k _ (by simp) hw.2.1, k _ (by simp) hw.2.2⟩
  · by_cases n : b ∈ ν.N
    · exact ⟨_, .inr (.inr rfl), unit (w758081 c.eqn.mem) (.inr (.inr rfl)) (v272779 ν c hd n).1⟩
    · exact ⟨_, .inl rfl, unit (w039688 c.eqn.mem) (.inl rfl) (w183710 ν c n)⟩
  · obtain ⟨h1, h2⟩ := hp j fun e => n ((w407262 ν).2 e)
    by_contra! i
    refine h2.not_ge ((w199476 (C := (Q j).1.valuationSubring.toSubring)).2 ⟨fun a _ => w425345 _ a, ?_⟩
      (k _ (.inr (.inl ⟨j, rfl⟩)) h1))
    rintro _ (rfl | rfl | rfl)
    exacts [i.1, ((w708764 ν.tr).1 c.mem).1 _ i.1, (map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ i.2)]
  · have i := (w407262 ν).1 e
    have n : b ∉ ν.N := i ▸ ν.off j
    obtain ⟨h1, h2, h3, h4⟩ := w905678 ν T c.v099498 i
    obtain ⟨w617143, w020316, -⟩ := w650588 ν.tr c.v099498 h1 (w041859 ν.tr (w324472 b) c.v099498 c.mem)
    refine ⟨unit (w928994 c.eqn.mem) (.inr (.inl rfl)) (w854430 ν c hd n (w377966 ν T (.inr ⟨j, i⟩) c.on c.lt)),
      fun y hy => w325967 ν.tr h1 (c'.w624591 ν.tr (w551681 hy)), ?_⟩
    rw [w289150.v294300, e]
    exact k _ (.inr (.inr ⟨j, rfl⟩)) (w598812 ν c.on n h1 h2 h4 h3 w617143 w020316)

omit c

theorem w126647 (T : ν.w021741) (hU : w652623 W U) (s : ¬ w492574 K U f) (hr : f ∈ U) :
    ∃ (b : v782116 L W) (z : L) (a : W) (G h : K[X][Y]), w955881 f z b a G h ∧ b.v807956 f = v807956 W f U := by
  obtain ⟨b, hb, e⟩ := (H.h.w354023 K L W H.rat f ν.tr U hU s).1
  obtain ⟨z, a, G, h, c⟩ := w499419 ν hb (w709432 ν.tr hU (w324472 b) e.symm hr) fun b' n _ =>
    (T.1 b' (.inl n)).imp fun a i => ⟨(W.valuation_le_one_iff _).1 i.1.le, i.2⟩
  exact ⟨b, z, a, G, h, c, e⟩

theorem w101965 (T : ν.w021741) (hd : d ≠ 0) {C : w385141 K L} (hC : w714403 d C) {k : ℕ} {η : L}
    (hη : w153433 W d k (C + ∑ j, v749107 (Q j)) f η) (hU : w652623 W U) (s : ¬ w492574 K U f) (hr : f ∈ U) :
    ∃ c : w289150 K L m, c.φ = f ∧ c.w115927 W U ∧ c.w767388 W.toSubring Q ∧
      w883243 (c.ring W.toSubring) (η / c.v222264 Q d ^ k) := by
  obtain ⟨b, z, a, G, h, c, e⟩ := w126647 ν T hU s hr
  obtain ⟨h', c', w456038, w475049⟩ := w284972 ν c T hd ((w000811 ν c T hd hC).v455516 ν hd c.on c.v099498 hη)
  exact ⟨w667821 ν z b G h', rfl, ⟨c.mem, c'.w234380, fun _ i => w033326 ν.tr hU (e ▸ c'.w624591 ν.tr i)⟩, w456038, w475049⟩

end w439130.v240138.w105062
