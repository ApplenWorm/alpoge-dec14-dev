import P.M50404

set_option autoImplicit false
noncomputable section
namespace w581521.w476154.v372819
open w245920 Finset w328453
variable {p n : ℕ} [Fact p.Prime] {u u' : w938593 p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {O : Subring ℂ} {s : ℂ →+* ℂ}
theorem w443571 (a : w676963 u e O) : ∃ J : ℚ_[p] →+* ℂ, (∀ c : ℤ_[p], J c ∈ e.range) ∧ ∀ c, ∃ m : ℕ, (p : ℂ) ^ m * J c ∈ e.range := by
  let z : ℤ_[p] →+* u.W := (u.j.comp PadicInt.Coe.ringHom).codRestrict _ fun c => (u.hW _).2 ⟨(u.hj _).1, (u.hj _).2.trans_le c.2⟩
  have i : Function.Injective (e.comp (PowerSeries.C.comp z)) := fun _ _ y =>
    Subtype.ext (u.j.injective (congrArg Subtype.val (PowerSeries.C_injective (a.inj y))))
  have k : ∀ c : ℤ_[p], IsFractionRing.lift i (c : ℚ_[p]) ∈ e.range := fun c => ⟨_, (IsFractionRing.lift_algebraMap i c).symm⟩
  refine ⟨_, k, fun c => ?_⟩
  obtain ⟨m, l⟩ := pow_unbounded_of_one_lt ‖c‖ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  exact ⟨m, by simpa using k ⟨p ^ m * c, by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_one₀ ((norm_nonneg c).trans_lt l)]; exact l.le⟩⟩
def w943200 (O : Subring ℂ) {N : ℕ → Subgroup (w413139 u e t)} (h : Antitone N) : Subring ℂ := v522024 p O ⊓
  { carrier := {x | ∃ m, ∀ g ∈ N m, g.1 x = x}
    one_mem' := ⟨0, fun _ _ => map_one _⟩
    zero_mem' := ⟨0, fun _ _ => map_zero _⟩
    neg_mem' := fun ⟨m, a⟩ => ⟨m, fun g v => by rw [map_neg, a g v]⟩
    mul_mem' := fun ⟨m, a⟩ ⟨m', a'⟩ => ⟨max m m', fun g v => by rw [map_mul, a g (h le_sup_left v), a' g (h le_sup_right v)]⟩
    add_mem' := fun ⟨m, a⟩ ⟨m', a'⟩ => ⟨max m m', fun g v => by rw [map_add, a g (h le_sup_left v), a' g (h le_sup_right v)]⟩ }

theorem w621571 : w750956 := fun cp w733344 fr w057762 w962180 w384715 sp w140793 p _ u e t O h2 a h n ρ u' s r g1 g2 => by
  classical
  have w087246 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have q0 := one_pos.trans w087246
  obtain ⟨N, w464246, hN⟩ := v005872 (⟨⟨fun g => ρ g.1, r.1.1⟩, fun g g' => r.1.2.1 _ g.2.1 _ g'.2.1⟩ : w413139 u e t →* _) (w040329 u e t)
  have nz : ∀ (m : ℕ) (g : w413139 u e t), ‖(w040329 u e t g).1 - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) ↔ g.1 (w882505 p m) = w882505 p m := fun m g => by
    rw [← w399102, map_sub, map_one, sub_eq_zero]; exact w939778
  choose b w747348 w277002 w583709 w462446 using fun m : ℕ => @w553282 p n _ u e t O w140793 h2 a h ρ r _ (zpow_pos q0 _) (N m) (hN m).1 (hN m).2.1
    fun g v => (((hN m).2.2 g).1 v).1
  obtain ⟨J, w585370, w153466⟩ := w443571 a
  have w430807 : e.range ≤ O := fun y m => (a.int _).2 (isIntegral_algebraMap (x := (⟨y, m⟩ : e.range)))
  have w605533 : ∀ (g : w509195) (m : ℕ) x, g (p ^ m * x) = p ^ m * g x := fun g m x => by rw [map_mul, map_pow, map_natCast]
  have w710860 : ∀ (g : w413139 u e t) c, g.1 (J c) = J c := fun g c => let ⟨m, f, y⟩ := w153466 c
    mul_left_cancel₀ (pow_ne_zero m v958648) (by rw [← w605533, ← y, g.2.1])
  letI : Algebra ℚ_[p] (w943200 O w464246) := (J.codRestrict (w943200 O w464246) fun c =>
    (⟨(w153466 c).imp fun _ y => w430807 y, 0, fun g _ => w710860 g c⟩ : J c ∈ w943200 O w464246)).toAlgebra
  have st : ∀ g : w413139 u e t, ∀ x ∈ w943200 O w464246, (w413139 u e t).subtype g x ∈ w943200 O w464246 := fun g x ⟨⟨m, v⟩, m', v'⟩ =>
    ⟨⟨m, (w605533 g.1 m x ▸ w329744 a g.2.1 v :)⟩, m', fun g' w => (congrArg (·.1 x) (show g' * g = g * (g⁻¹ * g' * g) by group)).trans
      (congrArg g.1 (v' _ ((hN m').1.conj_mem' _ w _)))⟩
  let α : w413139 u e t →* w943200 O w464246 ≃ₐ[ℚ_[p]] w943200 O w464246 := .mk' (fun g => .ofRingEquiv (f := v163401 _ _ st g) fun c => Subtype.ext (w710860 g c))
    fun _ _ => AlgEquiv.ext fun _ => rfl
  let ν : w943200 O w464246 → ℝ := fun x => ⨆ g : w413139 u e t, u'.v.ν (s (g.1 x))
  have le : ∀ (x : w943200 O w464246) (g : w413139 u e t), u'.v.ν (s (g.1 x)) ≤ ν x := fun x => le_ciSup (x.2.1.elim fun m v =>
    ⟨p ^ m, Set.forall_mem_range.2 fun g => by
      have := w042251 a g1 (w329744 a g.2.1 v)
      rwa [w605533, map_mul, map_mul, map_pow, map_pow, map_natCast, u'.v.hp.2, inv_pow, inv_mul_le_one₀ (pow_pos q0 m)] at this⟩)
  have nn := u'.v.ν.nonneg
  have sj := v638593 (u := u') (s.comp J) fun c => w042251 a g1 (w430807 (w585370 c))
  have hν : w224396 (p := p) ν := ⟨fun x => (nn _).trans (le x 1), by simp [ν], fun x y => ciSup_le fun g => by
      rw [Subring.coe_add, map_add, map_add]; exact (u'.v.w173738 _ _).trans (max_le_max (le x g) (le y g)), fun x y => ciSup_le fun g => by
      rw [Subring.coe_mul, map_mul, map_mul, map_mul]; exact mul_le_mul (le x g) (le y g) (nn _) ((nn _).trans (le x g)),
    fun c x => ciSup_le fun g => by
      rw [show (c • x).1 = J c * x from rfl, map_mul, w710860, map_mul, map_mul, show s (J c) = _ from sj c, (u'.hj c).2]
      exact mul_le_mul_of_nonneg_left (le x g) (norm_nonneg _),
    fun x z => Subtype.ext ((map_eq_zero s).1 (u'.v.ν.eq_zero.1 (((le x 1).trans_eq z).antisymm (nn _))))⟩
  have n1 : ∀ x : w943200 O w464246, ν x ≤ 1 ↔ x.1 ∈ O := fun x => ⟨fun l => x.2.1.elim fun m v => w962180 p u e t O h2 a h u' s x m g1 g2 v
    fun σ w => (le x ⟨σ, w⟩).trans l, fun v => ciSup_le fun g => w042251 a g1 (w329744 a g.2.1 v)⟩
  have w685942 := (v989340 w057762 fr w384715 h2 a h).2
  have ext : ∀ (s₀ : O →+* ℂ) (s' : v522024 p O →+* ℂ), (∀ (x : v522024 p O) (m : ℕ) h, (p : ℂ) ^ m * s' x = s₀ ⟨p ^ m * x, h⟩) → ∀ (τ : w509195)
      (g : w413139 u e t), (∀ x x' : O, g.1 x = x' → τ (s₀ x) = s₀ x') → ∀ x x' : v522024 p O, g.1 x = x' → τ (s' x) = s' x' :=
    fun s₀ s' k τ g w x x' y => x.2.elim fun m v => mul_left_cancel₀ (pow_ne_zero m v958648) (by
      have y' : g.1 (p ^ m * x) = p ^ m * x' := by rw [w605533, y]
      rw [← w605533, k x m v, k x' m (y' ▸ w329744 a g.2.1 v)]
      exact w _ _ y')
  have on : ∀ z, ∃ g : w413139 u e t, z = w040329 u e t g ∧ ∀ x ∈ v522024 p O, u'.v.ν (s (g.1 x)) = u'.v.ν (s x) := fun z => by
    obtain ⟨τ, m, c⟩ := (w733344 p u').2.1 z
    obtain ⟨g, c1, c2⟩ := w685942 u' (s.comp O.subtype) (fun x v => (u'.hW _).2 ⟨v.elim (fun ⟨f, y⟩ => (congrArg s y ▸ ((u'.hW _).1 (g1 f).1).1 :))
      fun ⟨j, y⟩ => (congrArg s y ▸ g2 j :), w042251 a g1 x.2⟩) τ m
    exact ⟨g, c1 z c, fun x v => (congrArg _ (ext _ (s.comp (v522024 p O).subtype) (fun x m _ => by simp) τ g c2 ⟨x, v⟩
      ⟨_, v.imp fun m v => (w605533 g.1 m x ▸ w329744 a g.2.1 v :)⟩ rfl).symm).trans (m.1 _)⟩
  have w226452 : ∀ j, w882505 p j ∈ O := fun j => w539601 a h j (w621790 j).pow_eq_one (Subring.subset_closure (.inr (.inr rfl)))
  let ζ : ℕ → w943200 O w464246 := fun j => ⟨w882505 p j, w537844 (w226452 j), j, fun g v => (nz j g).1 (((hN j).2.2 g).1 v).2⟩
  have w942729 : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, (p : ℝ) ^ (-m : ℤ) ≤ ε := fun ε y => (PadicInt.exists_pow_neg_lt p y).imp fun _ => le_of_lt
  have T : (w288164 hν α (w040329 u e t) (Set.range N)).w611102 ζ ⊤ := by
    refine ⟨h2, fun g x => (Equiv.mulRight (G := w413139 u e t) g).surjective.iSup_comp fun g => u'.v.ν (s (g.1 x.1)), ?_, fun ε y =>
      (w942729 ε y).elim fun m l => ⟨_, ⟨m, rfl⟩, fun g v => (((hN m).2.2 g).1 v).2.trans l⟩, ⟨dense_univ, fun y _ => ⟨fun _ => trivial,
        y.2.2.elim fun m v => ⟨_, ⟨m, rfl⟩, fun g w => Subtype.ext (v g w)⟩⟩⟩, ?_, ⟨Subtype.ext (show w882505 p 0 = 1 by simpa using (w621790 (p := p) 0).pow_eq_one),
      Subtype.ext ((map_sum (w943200 O w464246).subtype _ _).trans ((by simpa using w621790 (p := p) 1 : IsPrimitiveRoot (w882505 p 1) p).geom_sum_eq_zero
        (Fact.out : p.Prime).one_lt)), fun j => ⟨Subtype.ext (w290336 j), (n1 _).2 (w226452 j), fun g => Subtype.ext
          (w344779 g.1 j _ (w621790 j).pow_eq_one)⟩⟩, fun x _ f l => ?_⟩
    · rintro _ ⟨m, rfl⟩
      obtain ⟨_, i, -⟩ := hN m
      refine ⟨‹_›, i, Set.forall_mem_range.2 fun m' => ⟨_, ⟨max m m', rfl⟩, le_inf (w464246 le_sup_left) (w464246 le_sup_right)⟩,
        (v852754 (p := p) i.index_ne_zero).imp fun ε y => ⟨y.1, fun w l => ?_⟩⟩
      obtain ⟨v, rfl⟩ := y.2 w l
      obtain ⟨g, rfl, -⟩ := on v
      exact ⟨_, (N m).pow_index_mem g, map_pow (w040329 u e t) _ _⟩
    · rintro _ ⟨m, rfl⟩
      obtain ⟨_, _, i⟩ := hN m
      obtain ⟨j, k, x, y, c1, c2, w915672⟩ := v072991 w057762 fr sp h2 a h g1 g2 (N m) (b m) (w747348 m) (w277002 m) (w583709 m) fun g v w =>
        w462446 m g fun z => w ((i g).2 ⟨z, (nz m g).2 (w579291.1 v m)⟩)
      have c0 : ∀ w, (∃ i, w = x i ∨ w = y i) → w ∈ w943200 O w464246 := fun w v => ⟨(c1 w v).1, max j m, fun g z => w769427
        ((nz j g).1 (((hN j).2.2 g).1 (w464246 le_sup_left z)).2) (w583709 m g (w464246 le_sup_right z)) (c1 w v).2.1⟩
      have w905775 : ∀ w : w943200 O w464246, (∃ i, w.1 = x i ∨ w.1 = y i) → (∀ g ∈ N m ⊓ (w040329 u e t).ker, α g w = w) ∧ ν w ≤ p := fun w v =>
        ⟨fun g z => Subtype.ext (w769427 (w579291.1 z.2 j) (w583709 m g z.1) (c1 w v).2.1), ciSup_le fun g => by
          obtain ⟨g', d1, d2⟩ := on (w040329 u e t g)
          rw [← mul_inv_cancel_left g' g]
          exact (d2 _ (st (g'⁻¹ * g) _ w.2).1).trans_le ((c1 w v).2.2 (g'⁻¹ * g) (by
            rw [MonoidHom.mem_ker, map_mul, map_inv, d1, inv_mul_cancel]))⟩
      refine ⟨_, fun i => ⟨x i, c0 _ ⟨i, .inl rfl⟩⟩, fun i => ⟨y i, c0 _ ⟨i, .inr rfl⟩⟩, ⟨y 0, c0 _ ⟨0, .inr rfl⟩⟩, fun w v => ⟨trivial,
        w905775 w (v.elim (fun z => ⟨0, .inr (congrArg Subtype.val z)⟩) (Exists.imp fun _ => Or.imp (congrArg Subtype.val)
          (congrArg Subtype.val)))⟩, fun g v => Subtype.ext (((map_sum (w943200 O w464246).subtype _ _).trans (c2 g v)).trans
            (apply_ite Subtype.val _ _ _).symm), Subtype.ext (((w943200 O w464246).subtype.toAddMonoidHom.map_finsum
              (Set.toFinite (α := (w040329 u e t).ker ⧸ (N m).subgroupOf (w040329 u e t).ker) _)).trans w915672)⟩
    · obtain ⟨j, v⟩ := (w412431 a h ∅ (x := x.1) fun g w _ => congrArg Subtype.val (f g w)).exists
      obtain ⟨P, y⟩ : x.1 ∈ (Polynomial.eval₂RingHom (w661631 e (t j) 1).subtype (w882505 p j)).range := Subring.closure_le.2 (by
        rintro z (w | rfl | rfl)
        exacts [⟨.C ⟨z, Subring.subset_closure (.inl w)⟩, Polynomial.eval₂_C _ _⟩, ⟨.C ⟨_, Subring.subset_closure (.inr (.inl rfl))⟩,
          Polynomial.eval₂_C _ _⟩, ⟨.X, Polynomial.eval₂_X _ _⟩])
        (v666667 w057762 fr h2 a h j (w621790 j).pow_eq_one ((n1 x).1 l) (by simpa only [coe_empty, Set.union_empty, Subfield.closure_eq] using v))
      have c0 : ∀ (c : w661631 e (t j) 1) (g : w413139 u e t), g.1 c = c := fun c g =>
        (Subring.closure_le (t := g.1.toRingHom.eqLocus (RingHom.id ℂ))).2 (by
          rintro _ (⟨f, rfl⟩ | rfl | rfl)
          exacts [g.2.1 f, g.2.2 j, map_one g.1]) c.2
      have c1 := fun c : w661631 e (t j) 1 => w539601 a h j (one_pow _) c.2
      rw [show x = ∑ i ∈ range (P.natDegree + 1), (⟨_, w537844 (c1 (P.coeff i)), 0, fun g _ => c0 _ g⟩ * ζ j ^ i : w943200 O w464246) from
        Subtype.ext ((map_sum (w943200 O w464246).subtype _ _).trans ((Polynomial.eval₂_eq_sum_range _ _).symm.trans y)).symm]
      exact sum_mem fun i _ => AddSubgroup.subset_closure ⟨(⟨_, w537844 (c1 (P.coeff i)), 0, fun g _ => c0 _ g⟩ : w943200 O w464246), trivial, j, i,
        fun g _ => Subtype.ext (c0 _ g), ((n1 _).2 (c1 _)).trans w087246.le, rfl⟩
  obtain ⟨S, ι, κ, c1, T', c2, w915672, w905775, w383179⟩ := cp p _ _ T
  have mk : ∀ N' : Subgroup S.G, ∀ g, κ.symm g ∈ N' ↔ g ∈ N'.map κ.toMonoidHom := fun _ _ => Subgroup.mem_map_equiv.symm
  refine ⟨S, (w413139 u e t).subtype.comp κ.toMonoidHom, ⟨_, _, T'⟩, c1, Set.ext fun σ => ⟨fun ⟨g, y⟩ => y ▸ (κ g).2, fun v =>
    ⟨κ.symm ⟨σ, v⟩, congrArg Subtype.val (κ.apply_symm_apply _)⟩⟩, fun ε y => (w942729 ε y).elim fun m l => ⟨(N m).comap κ.toMonoidHom,
      (w905775 _).2 ⟨m, (Subgroup.map_comap_eq_self_of_surjective κ.surjective _).symm⟩, fun g v i j => by
        rw [← w581521.w476154.J.w390512]; exact ((((hN m).2.2 _).1 v).1 i j).trans l⟩, fun u₀ S₀ ι₀ k₀ s₀ M w => ?_⟩
  obtain ⟨s', k⟩ := w099386 (p := p) s₀
  have w450000 : ∀ (x : v522024 p O) v, s' x = s₀ ⟨x, v⟩ := fun x v => by simpa using k x 0 (by simpa using v)
  have w456038 := w301840 a s₀ fun x v => w x (.inl v)
  let φ : w943200 O w464246 →+* ℂ := s'.comp (Subring.inclusion inf_le_left)
  have w303567 : ∀ x : w943200 O w464246, x.1 ∈ O → u₀.v.ν (φ x) ≤ 1 := fun x v => (congrArg _ (w450000 ⟨x, x.2.1⟩ v)).trans_le (w456038 _)
  have w475049 := v638593 (u := u₀) (φ.comp (algebraMap _ _)) fun c => w303567 _ (w430807 (w585370 c))
  obtain ⟨f, f1, f2⟩ := w383179 S₀ ⟨ι₀.toRingHom.comp φ, fun c => (congrArg ι₀ (w475049 c)).trans (M.cp.2.2 c).symm⟩ M.cp.1 fun x =>
    (M.cp.2.1 _).trans_le (not_lt.1 fun l => by
      obtain ⟨d, i, w674330, w399631⟩ := w938749 (p := p) (norm_nonneg _) l
      have := w303567 _ ((n1 _).1 (((norm_smul ((p : ℚ_[p]) ^ i) (x ^ d)).trans_le (by
        rw [Padic.norm_p_zpow, zpow_neg, inv_mul_le_one₀ (zpow_pos q0 _)]; exact (norm_pow_le x d).trans w674330))))
      change u₀.v.ν (φ (algebraMap ℚ_[p] (w943200 O w464246) _ * @id (w943200 O w464246) x ^ d)) ≤ 1 at this
      rw [map_mul, map_mul, map_pow, map_pow, show φ _ = _ from w475049 _, (u₀.hj _).2, Padic.norm_p_zpow, zpow_neg,
        inv_mul_le_one₀ (zpow_pos q0 _)] at this
      exact w399631.not_ge this)
  replace f1 : ∀ x : w943200 O w464246, f (ι x) = ι₀ (φ x) := fun x => DFunLike.congr_fun f1 x
  have w835748 : ∀ g, k₀ g ∈ u₀.G ∅ := fun g => M.w670872.2.1 ▸ ⟨g, rfl⟩
  have w249014 : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun x => (one_mul ‖x‖).symm ▸ f2 x
  refine ⟨f, f2, fun N' v => ?_, fun y y' x z => norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε ε0 => ?_)⟩
  · obtain ⟨m, q⟩ := (w905775 _).1 v
    refine (M.w955998.2 (insert (w882505 p m) ((b m).attach.image fun x : b m => s₀ ⟨x.1, w277002 m _ x.2⟩)) ((forall_mem_insert _ _ _).2
      ⟨(IsIntegral.of_pow (pp (p := p) m) (by rw [(w621790 m).pow_eq_one]; exact isIntegral_one)).isAlgebraic, forall_mem_image.2 fun x _ => ?_⟩)).imp
      fun N₀ v₀ => ⟨v₀.1, fun σ z => ?_⟩
    · letI := (Subring.inclusion w430807).toAlgebra
      exact (((isIntegral_algHom_iff (⟨O.subtype, fun _ => rfl⟩ : O →ₐ[e.range] ℂ) O.subtype_injective).1
        ((a.int _).1 (w277002 m _ x.2))).map_of_comp_eq ((s₀.comp (Subring.inclusion w430807)).codRestrict u₀.K fun y =>
          ((u₀.hW _).1 (w _ (.inl y.2))).1) s₀ rfl).isAlgebraic
    obtain ⟨g, d1, d2⟩ := w685942 u₀ s₀ w _ (w835748 σ)
    have d3 := (v₀.2 σ z).2.2
    have w219224 : κ (κ.symm g) = g := κ.apply_symm_apply g
    refine ⟨κ.symm g, (mk _ _).2 (q ▸ ((hN m).2.2 g).2 ⟨by_contra fun y => ?_, by
      rw [← d1 _ (w344779 _), ← w399102, map_sub, map_one, sub_eq_zero]; exact w939778.2 (d3 _ (mem_insert_self _ _))⟩),
      (d1 _ (M.w670872.2.2 σ).1).trans (((w915672 _).1.trans (congrArg _ w219224)).symm), fun x x' y => d2 x x' ((congrArg (·.1 x.1) w219224).symm.trans y), fun x => congrFun
        (DenseRange.equalizer (f := ι) T'.w942729.1 (w249014.comp (AddMonoidHomClass.isometry_of_norm _ (T'.iso _)).continuous)
          ((AddMonoidHomClass.isometry_of_norm (S₀.a σ) (ι₀.surjective.forall.2 fun x => by
            rw [(M.w670872.2.2 σ).2, M.cp.2.1, M.cp.2.1, (w835748 σ).1])).continuous.comp w249014) (funext fun x => ?_)) x⟩
    · obtain ⟨l, d, x, x', v1, v2⟩ := w462446 m g y
      have := congrArg s₀ (show ∑ i, (⟨_, w277002 m _ (v1 i).1⟩ : O) * (⟨_, w329744 a g.2.1 (w277002 m _ (v1 i).2)⟩ - ⟨_, w277002 m _ (v1 i).2⟩) = p ^ l from
        Subtype.ext ((map_sum O.subtype _ _).trans (v2.trans (by simp))))
      rw [map_sum, map_pow, map_natCast] at this
      exact pow_ne_zero l v958648 (this.symm.trans (sum_eq_zero fun i _ => by
        rw [map_mul, map_sub, ← d2 ⟨_, w277002 m _ (v1 i).2⟩ ⟨_, w329744 a g.2.1 (w277002 m _ (v1 i).2)⟩ rfl,
          d3 _ (mem_insert_of_mem (mem_image_of_mem _ (mem_attach _ ⟨_, (v1 i).2⟩))),
          sub_self, mul_zero]))
    · change f (S.a _ (ι x)) = S₀.a σ (f (ι x))
      erw [(w915672 _).2, w219224, f1, f1, (M.w670872.2.2 σ).2]
      exact congrArg ι₀ (ext s₀ s' k _ g d2 _ _ rfl).symm
  · subst y
    obtain ⟨_, ⟨y, rfl⟩, d⟩ := T'.w942729.1.exists_dist_lt x ε0
    rw [dist_eq_norm] at d
    rw [zero_add, ← sub_add_cancel x (ι y)]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le d.le ((c2 y).trans_le (ciSup_le fun g => ?_)))
    have := (f2 _).trans (((T'.iso (κ.symm g) _).trans_lt d).le)
    erw [map_sub, map_sub, z, zero_sub, norm_neg, (w915672 _).2, κ.apply_symm_apply, f1, M.cp.2.1] at this
    refine le_of_eq_of_le (congrArg _ ((α g y).2.1.elim fun m v => mul_left_cancel₀ (pow_ne_zero m (v958648 (p := p))) ?_)) this
    exact Eq.symm ((k _ m v).trans ((y' _).trans (by rw [map_mul, map_pow, map_natCast]; rfl)))

end w581521.w476154.v372819
