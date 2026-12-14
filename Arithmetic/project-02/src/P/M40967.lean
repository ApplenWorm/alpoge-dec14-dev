import P.M33728

noncomputable section
namespace w439130.v240138.w105062
open w563048.V IsLocalRing Polynomial IntermediateField Module w235297
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L]
  {W : ValuationSubring K} [H : v479324 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : v782116 L W} {V : v005280 L W}
  {m : ℕ} {Q : Fin m → v921748 K L} (ν : w984841 W f Q)

theorem w620740 {k F : Type} [Field k] [Field F] [Algebra k F] (P : v921748 k F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.v121985 (x / y) = P.v121985 x - P.v121985 y := by
  rw [eq_sub_iff_add_eq, ← P.v232594 (div_ne_zero hx hy) hy, div_mul_cancel₀ _ hy]

theorem w956631 {k F : Type} [Field k] [Field F] [Algebra k F] {P : v921748 k F} {x y : F} (h : P.1 x = P.1 y) :
    P.v121985 x = P.v121985 y := by rw [v921748.v121985, h, v921748.v121985]

def w667821 (z : L) (b : v782116 L W) (G h : K[X][Y]) : w289150 K L m :=
  ⟨f, z, G, h, if e : ∃ j, ν.w538610 j = b then some e.choose else none⟩

theorem w407262 {G h : K[X][Y]} {j} : (w667821 ν z b G h).w538610 = some j ↔ ν.w538610 j = b := by
  simp only [w667821]
  split_ifs with e
  · rw [Option.some_inj]
    exact ⟨fun i => i ▸ e.choose_spec, fun i => ν.inj (e.choose_spec.trans i.symm)⟩
  · exact iff_of_false (by simp) fun i => e ⟨j, i⟩

theorem w233698 (hb : b.1 ∈ w037300 W f) {j} (e : b.v807956 f = (ν.w538610 j).v807956 f) : ν.w538610 j = b :=
  (only ν (ν.w256846 j) (ν.off j) hb e).symm

theorem w377966 (T : ν.w021741) (s : b ∈ ν.N ∨ b ∈ Set.range ν.w538610) (hb : b.1 ∈ w037300 W f) {a : W}
    (h : b.ring.valuation (f - algebraMap K L a) < 1) : b.2.v121985 (b.1.v040221 (f - algebraMap K L a)) = 1 := by
  obtain ⟨a', h1, h2⟩ := T.1 b s
  rwa [w177018 hb.1 (a' := ⟨a', (W.valuation_le_one_iff _).1 h1.le⟩) (w284075.1 h).2 (w861821 h2).2.2]

theorem w905678 (T : ν.w021741) (hr : f ∈ b.ring) {j} (e : ν.w538610 j = b) :
    v807956 W f (w404988 W (Q j)) = b.v807956 f ∧ f - algebraMap K L ((Q j).ev f) ∈ b.v807956 f ∧
      (Q j).1 (f - algebraMap K L ((Q j).ev f)) < 1 ∧ b.2.v121985 (b.1.v040221 (f - algebraMap K L ((Q j).ev f))) = 1 := by
  subst e
  have m := w041859 ν.tr (w324472 _) hr w433468
  obtain ⟨h1, h2, h3⟩ := w650588 ν.tr hr (ν.centre j).symm m
  exact ⟨(ν.centre j).symm, h1, h2,
    w377966 ν T (.inr ⟨j, rfl⟩) (ν.w256846 j) (a := ⟨_, (w325967 ν.tr (ν.centre j).symm m).2⟩) h3⟩

theorem w217743 (T : ν.w021741) (hb : b.1 ∈ w037300 W f) (hr : f ∈ b.ring) (G h : K[X][Y]) :
    (∀ P, v807956 W f (w404988 W P) = b.v807956 f → P.v121985 ((w667821 ν z b G h).v294300 Q) = (∑ j, v749107 (Q j)) P) ∧
    ∀ b' : v782116 L W, b'.1 ∈ w037300 W f → b'.v807956 f = b.v807956 f → b'.1.v040221 ((w667821 ν z b G h).v294300 Q) ≠ 0 ∧
      b'.2.v121985 (b'.1.v040221 ((w667821 ν z b G h).v294300 Q)) = ∑ j, if ν.w538610 j = b' then 1 else 0 := by
  have w456038 {P j} (e : v807956 W f (w404988 W P) = b.v807956 f) (i : Q j = P) : ν.w538610 j = b :=
    w233698 ν hb (by rw [ν.centre, i, e])
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  cases hm : (w667821 ν z b G h).w538610 with
  | none =>
    have n (j) : ν.w538610 j ≠ b := fun i => by simp [(w407262 ν).2 i] at hm
    simp only [w289150.v294300, hm, Option.elim, v005280.w668737]
    refine ⟨fun P e => ?_, fun b' _ e => ⟨one_ne_zero, ?_⟩⟩
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun i => n j (w456038 e i)]; simp [v921748.v121985]
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun i => n j (w233698 ν hb (by rw [i, e]))]; simp [v921748.v121985]
  | some j =>
    have i := (w407262 ν).1 hm
    obtain ⟨h1, h2, h3, h4⟩ := w905678 ν T hr i
    obtain ⟨h5, w911673⟩ := ((H.h.w069986 K L W H.rat f m Q ν).2 b hb (i ▸ ν.off j) _ h1).2 _ h2 h4 h3
    rw [show (w667821 ν z b G h).v294300 Q = f - algebraMap K L ((Q j).ev f) by rw [w289150.v294300, hm]; rfl]
    refine ⟨fun P e => ?_, fun b' hb' e => ?_⟩
    · rw [Finset.sum_eq_single j (fun j' _ n => if_neg fun i' => n (ν.inj ((w456038 e i').trans i.symm))) (by simp)]
      split_ifs with s
      · exact s ▸ h5
      · rw [v921748.v121985, (w325967 ν.tr e h2).1.antisymm (not_lt.1 fun l => s (w911673 P e l).symm)]; simp
    · obtain rfl := only ν hb (i ▸ ν.off j) hb' e
      rw [Finset.sum_eq_single j (fun j' _ n => if_neg fun i' => n (ν.inj (i'.trans i.symm))) (by simp), if_pos i]
      exact ⟨(w861821 h4).1, h4⟩

structure v893965 (d : Derivation K L L) (C : w385141 K L) (O : Subring L) (l : L) : Prop where
  ne : l ≠ 0
  w630204 : ∀ P, v807956 W f (w404988 W P) = O → P.v121985 l = -(C + ∑ j, v749107 (Q j) : w385141 K L) P
  closed : ∀ b : v782116 L W, b.1 ∈ w037300 W f → b.v807956 f = O → ∀ x δ, w132905 d x b.1 δ → b.1.v040221 (l / d x) ≠ 0 ∧
    b.2.v121985 (b.1.v040221 (l / d x)) = b.2.v121985 (δ b.2.u) - (if b ∈ ν.N then 1 else 0) - ∑ j, if ν.w538610 j = b then 1 else 0

variable {a : W} {G h p : K[X][Y]} (c : w955881 f z b a G h) {d : Derivation K L L}
include c ν

theorem w527305 {P : v921748 K L} (e : v807956 W f (w404988 W P) = b.v807956 f) :
    P.1 (d f / aevalAeval f z (derivative G)) = P.1 (d P.u) := by
  have l := w041859 ν.tr (w324472 b) c.v099498
  have f1 := (w325967 ν.tr e (l w433468)).1
  have u : P.1 (aevalAeval f z h) = 1 := (w325967 ν.tr e (c.w840370 ν.tr c.hmem)).1.antisymm (not_lt.1 fun i =>
    (w564741 ν.tr (w667199 W P) (w324472 b) e (e ▸ c.w840370 ν.tr c.hmem) (w217868 i)).ne c.hunit)
  have key (y) (hy : ∀ P : v921748 K L, P.1 f ≤ 1 → P.1 y ≤ 1) : aevalAeval f z h * y ∈ gen (⊤ : Subring K) {f, z} := by
    rcases eq_or_ne y 0 with rfl | w253539
    · simp
    obtain ⟨μ, w310890, -, m⟩ := v563462 (W := W) ν.tr w253539 hy
    have := mul_mem (w095858 le_top le_rfl (c.denom _ m)) (w394308 (Subring.mem_top μ))
    rwa [mul_assoc, div_mul_cancel₀ _ (by simpa)] at this
  refine w630204 c.eqn ν.tr d P f1 (w325967 ν.tr e (l c.mem)).1 fun x hx => ?_
  have := w275895 ν.tr
  obtain ⟨s, hs⟩ := w497903 ν.tr inferInstance
  have reg (q : L → K[X]) (P : v921748 K L) (i : P.1 f ≤ 1) : P.1 (∑ g ∈ s, aeval f (q g) * g) ≤ 1 :=
    P.1.map_sum_le fun g hg => (map_mul _ _ _).trans_le (mul_le_one' (w814209 P i _) ((hs P i).1 g hg))
  obtain ⟨q, q', w456038, w475049⟩ := (hs P f1).2 x hx
  exact ⟨_, key _ (reg q'), by rw [map_mul, u, w456038, one_mul], by rw [mul_assoc, mul_comm _ x, w475049]; exact key _ (reg q)⟩

theorem w868486 (hd : d ≠ 0) (hb : b'.1 ∈ w037300 W f) (e : b'.v807956 f = b.v807956 f) {δ} (D : w132905 d x b'.1 δ) :
    b'.1.v040221 (aevalAeval f z (derivative G)) ≠ 0 ∧
      b'.2.v121985 (δ (b'.1.v040221 f) / b'.1.v040221 (aevalAeval f z (derivative G))) =
      b'.2.v121985 (δ b'.2.u) - if b' ∈ ν.N then 1 else 0 := by
  have w085608 := w823926 D.1 (w601184 hb)
  by_cases n : b ∈ ν.N
  · obtain ⟨h1, h2, h3⟩ := (v272779 ν c hd n).2 b' hb e.symm
    have := w956631 (w985506 D.1 _ h2).2
    rw [w801061 hb.1, map_sub, δ.map_algebraMap, sub_zero] at this
    exact ⟨(w861821 h1).1, by rw [w620740 _ w085608 (w861821 h1).1, this, h1, if_pos h3]⟩
  · obtain rfl := only ν c.on n hb e
    have u := (w095504.1 (w183710 ν c n)).2
    have k := congrArg b'.2.1 (eq_neg_of_add_eq_zero_left (w201967 ν c hb D))
    rw [Valuation.map_neg, map_mul, map_mul, u, one_mul, (w985506 D.1 _ c.one).2] at k
    have w253539 : b'.1.v040221 (aevalAeval f z (derivative G)) ≠ 0 := fun i => w085608 (by rw [i] at k; simpa using k)
    refine ⟨w253539, ?_⟩
    rw [if_neg n, sub_zero]
    exact w956631 (by rw [map_div₀, k, mul_div_cancel_left₀ _ (by simpa)])

theorem w000811 (T : ν.w021741) (hd : d ≠ 0) {C : w385141 K L} (hC : w714403 d C) :
    v893965 ν d C (b.v807956 f) ((w667821 ν z b G h).v222264 Q d) := by
  obtain ⟨w456038, w475049⟩ := w217743 (z := z) ν T c.on c.v099498 G h
  have el : (w667821 ν z b G h).v222264 Q d = d f / aevalAeval f z (derivative G) / (w667821 ν z b G h).v294300 Q :=
    (div_div _ _ _).symm
  rw [el]
  generalize (w667821 ν z b G h).v294300 Q = ε at w456038 w475049
  have ε0 : ε ≠ 0 := fun i => (w475049 b c.on rfl).1 (i ▸ b.1.w156057)
  have w010263 := div_ne_zero (w823926 hd ν.tr) (w198333 c.eqn ν.tr)
  refine ⟨div_ne_zero w010263 ε0, fun P e => ?_, fun b' hb e x δ D => ?_⟩
  · rw [w620740 _ w010263 ε0, w456038 P e, w956631 (w527305 ν c e), Finsupp.add_apply, hC P]; ring
  · obtain ⟨w253539, h1⟩ := w868486 ν c hd hb e D
    obtain ⟨e0, h2⟩ := w475049 b' hb e
    obtain ⟨f1, f2⟩ := D.2 f hb.1
    have w223984 := b'.1.w341591.1 w253539
    have n := div_ne_zero (w823926 D.1 (w601184 hb)) w253539
    rw [div_right_comm _ ε, div_right_comm _ _ (d x), b'.1.w902229 (by rwa [← v171196, map_div₀, w223984, div_one, v171196])
      (b'.1.w341591.1 e0), b'.1.w902229 f1 w223984, f2, w620740 _ n e0, h1, h2]
    exact ⟨div_ne_zero n e0, rfl⟩

end w439130.v240138.w105062
