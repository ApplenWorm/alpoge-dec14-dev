import P.M22254

set_option autoImplicit false
noncomputable section
namespace w581521.v977017
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {S T : Set (v921748 L)} {l k : ℕ} {ζ : L} {v : v921748 L} {a x : w141995 L} {H : AddSubgroup (w385141 L)}

def w932892 (S : Set (v921748 L)) : AddSubgroup (w385141 L) := ⨅ v ∈ S, (Finsupp.applyAddHom v).ker
theorem w741378 {d : w385141 L} : d ∈ w932892 S ↔ ∀ v ∈ S, d v = 0 := by simp only [w932892, AddSubgroup.mem_iInf]; rfl
def w542467 (S : Set (v921748 L)) (k e : ℕ) (d : w385141 L) : Prop := ∃ z ∈ V S k, ∃ c ∈ w932892 S, d = w269440 z + e • c
theorem v048702 {d d' : w385141 L} (m : d' ∈ H) (h : ∀ v, d v ≠ d' v → .single v 1 ∈ H) : d ∈ H :=
  sub_add_cancel d d' ▸ add_mem (gen fun v q => h v (sub_ne_zero.1 q)) m
theorem w487940 : x ∈ V S k ⊔ v031281 l ↔ ∃ c, x - l • c ∈ V S k := AddSubgroup.mem_sup.trans
  ⟨fun ⟨_, p, _, ⟨c, q⟩, e⟩ => ⟨c, w836718 (sub_eq_of_eq_add (e.symm.trans (congrArg _ q.symm))) p⟩,
    fun ⟨c, p⟩ => ⟨_, p, _, ⟨c, rfl⟩, sub_add_cancel _ _⟩⟩
theorem w691462 (h : w161593 v l = 1) : w467740 l a v ↔ a ∈ V {v} 0 ⊔ v031281 l := by
  rw [w487940, w467740, h, one_pow]; exact exists_congr fun _ => ⟨fun q _ e => e ▸ q, fun q => q v rfl⟩
theorem w323422 (p : l.Prime) (m : a ∈ U {v}) (n : a ∉ V {v} 0 ⊔ v031281 l) (q : x ∈ U {v}) : ∃ j : Fin l, x - j.1 • a ∈ V {v} 0 ⊔ v031281 l := by
  have := Fact.mk p
  obtain ⟨g, -, h, -⟩ := w093081 v
  obtain ⟨i, e⟩ := h a m
  obtain ⟨s, f⟩ := h x q
  have z : (i : ZMod l) ≠ 0 := fun z => by
    obtain ⟨t, rfl⟩ := (ZMod.natCast_eq_zero_iff i l).1 z
    exact n (w487940.2 ⟨t • g, mul_smul l t g ▸ e⟩)
  obtain ⟨t, r⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (s - ((s : ZMod l) / i).val * i) l).1 (by simp [z])
  refine ⟨⟨_, ((s : ZMod l) / i).val_lt⟩, w487940.2 ⟨t • g, w836718 ?_ (sub_mem f (nsmul_mem e ((s : ZMod l) / i).val))⟩⟩
  linear_combination (norm := module) r • g
theorem w686555 (f : T.Finite) (h : ∀ t ∈ T, w161593 t l = 1) (m : ∀ t ∈ T, x ∈ V {t} 0 ⊔ v031281 l) (k : ℕ) : x ∈ V T k ⊔ v031281 l := by
  choose! c e using fun t q => w487940.1 (m t q)
  obtain ⟨y, q⟩ := w482316 f c 0
  obtain ⟨z, r⟩ := w841737 h (show x - l • y ∈ V T 0 from fun t i => w836718 (H := V {t} 0) (a := x - l • y) (by module)
    (sub_mem (e t i) (nsmul_mem (q t i) l)) t rfl) k
  exact w487940.2 ⟨y + z, by rwa [smul_add, ← sub_sub]⟩
theorem v010201 (z : l ≠ 0) : (v031281 l).relIndex (U S) = v337716 (U S) (nsmulAddMonoidHom l) := by
  rw [← AddSubgroup.inf_relIndex_right]
  refine congrArg (AddSubgroup.relIndex · _) (le_antisymm ?_ (by rintro _ ⟨x, q, rfl⟩; exact ⟨⟨x, rfl⟩, nsmul_mem q l⟩))
  rintro _ ⟨⟨x, rfl⟩, q⟩
  exact ⟨x, fun v m => (smul_eq_zero.1 ((map_nsmul _ _ _).symm.trans (q v m))).resolve_left z, rfl⟩
theorem low (p : l.Prime) (z : IsPrimitiveRoot ζ l) (f : S.Finite) :
    l ^ (Nat.card S + finrank ℤ (U (F := L) .univ) + 1) ≤ (v031281 l).relIndex (U Sᶜ) := by
  obtain ⟨_, e, -⟩ := w640532 f
  obtain ⟨a, b⟩ := v857391 (H := U Sᶜ) p.ne_zero
  rw [v010201 p.ne_zero, a, e, pow_succ]
  refine Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero b) ?_)
  rw [w219224, AddSubgroup.relIndex_bot_left]
  exact (dvd_of_eq ((IsPrimitiveRoot.coe_units_iff (ζ := Units.mk0 ζ (z.ne_zero p.ne_zero))).1 z).eq_orderOf).trans (AddSubgroup.addOrderOf_dvd_natCard _
    (x := mk ζ (z.ne_zero p.ne_zero)) ⟨fun v _ => w733495.2 (w319515 _ p.ne_zero ((congrArg _ z.1).trans (map_one _))),
      w931046 ((w274853 _ _).trans z.1)⟩)
theorem w886839 (p : l.Prime) (z : IsPrimitiveRoot ζ l) (f : S.Finite) (h : ∀ v ∈ S, exp (-(k : ℤ)) ≤ w161593 v l ^ l) :
    (V S k ⊔ v031281 l).index ≠ 0 ∧ (V S k ⊔ v031281 l).index ≤ l ^ (2 * Nat.card S + finrank ℚ L) := by
  have := f.to_subtype
  obtain ⟨_, e, s⟩ := w640532 f
  let π := QuotientAddGroup.mk' (V S k)
  have w794211 : π.ker = V S k := QuotientAddGroup.ker_mk' _
  have t := AddSubgroup.map_top_of_surjective π (QuotientAddGroup.mk'_surjective _)
  obtain ⟨_, f2⟩ := w384863 (H := U Sᶜ) π
  obtain ⟨_, w207706⟩ := w262149 (le_top (a := (U Sᶜ).map π)) (by
    rw [← t, AddSubgroup.relIndex_map_map, top_sup_eq, AddSubgroup.relIndex_top_right, w794211]; exact (s k).1)
  obtain ⟨a, b⟩ := v857391 (H := (⊤ : AddSubgroup (w141995 L ⧸ V S k))) p.ne_zero
  rw [w794211, (s k).2, e, w207706, add_left_inj] at f2
  rw [v337716, show AddSubgroup.map (nsmulAddMonoidHom l) ⊤ = (v031281 l).map π from le_antisymm (by rintro _ ⟨⟨x⟩, -, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩)
    (by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨π x, trivial, rfl⟩), AddSubgroup.relIndex_top_right, AddSubgroup.index_map, w794211,
    AddMonoidHom.range_eq_map, t, AddSubgroup.index_top, mul_one, sup_comm, f2] at a
  have w702372 : (l : L) ≠ 0 := Nat.cast_ne_zero.2 p.ne_zero
  have := Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {(l : 𝓞 L)}) (mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 p.ne_zero))
  obtain ⟨ρ, o⟩ := w243900 f (fun _ => k + 1) 0
  have m : ∀ q : ↥(⊤ ⊓ (nsmulAddMonoidHom (α := w141995 L ⧸ V S k) l).ker), l • q.1.out ∈ V S k := fun q =>
    w794211.le ((map_nsmul π l _).trans ((congrArg (l • ·) (QuotientAddGroup.out_eq' q.1)).trans q.2.2))
  choose! i w674330 _ w399631 using fun q v (j : v ∈ S) => w022064 (w161593 v) z p.pos ((congrArg (w161593 v <| · - 1) (w274853 _ l)).ge.trans_lt ((m q v j).trans_le (h v j)))
  choose c hc using fun q : ↥(⊤ ⊓ (nsmulAddMonoidHom (α := w141995 L ⧸ V S k) l).ker) => v987712 f (t := fun v => l * (u q.1.out - ζ ^ i q v) / u ρ) (fun v j => by
    rw [map_div₀, map_mul, w399631 q v j, ← w274853, v323729.1 (o v j).1, div_le_one₀ exp_pos, ← lt_mul_exp_iff_le exp_ne_zero, ← exp_add,
      neg_add, neg_add_cancel_right]
    exact m q v j) fun v => w127435 (v := v) w702372
  refine ⟨a.trans_ne (mul_ne_zero (pow_ne_zero _ p.ne_zero) b), a.trans_le ?_⟩
  rw [two_mul, add_assoc, pow_add]
  refine Nat.mul_le_mul_left _ ((v498322 (fun q => (fun v : S => (⟨i q v, w674330 q v v.2⟩ : Fin l), Ideal.Quotient.mk (Ideal.span {(l : 𝓞 L)}) (c q)))
    fun q r j => ?_).2.trans_eq (by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, pow_add, ← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]; rfl))
  rw [← QuotientAddGroup.out_eq' q.1, ← QuotientAddGroup.out_eq' r.1]
  refine w794211.ge (w117315.2 fun v n => ?_)
  obtain ⟨d, w367541⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrArg Prod.snd j))
  have w630743 : i q v = i r v := congrArg Fin.val (congrFun (congrArg Prod.fst j) ⟨v, n⟩)
  have := Valuation.map_add_le _ (Valuation.map_sub_lt _ (hc r v n) (hc q v n)).le (show w161593 v (w271445 (c q - c r)) ≤ w161593 v l by
    rw [w367541, map_mul, map_mul, map_natCast]; exact mul_le_of_le_one_right' (w554971 d))
  rw [w630743, map_sub, show ∀ a b x y w : L, a - l * (y - w) / u ρ - (b - l * (x - w) / u ρ) + (b - a) = l * ((x - y) / u ρ) from
    fun _ _ _ _ _ => by ring, map_mul, mul_le_iff_le_one_right (zero_lt_iff.2 (w127435 w702372)), map_div₀, v323729.1 (o v n).1,
    div_le_one₀ exp_pos] at this
  rw [w319515 (w161593 v) p.ne_zero ((congrArg (w161593 v) (w274853 _ l)).symm.trans (w733495.1 (w658721 (m r) v n))), mul_one]
  exact this.trans_lt (exp_lt_exp.2 (by omega))

theorem v233583 [IsTotallyComplex L] (p : l.Prime) (z : IsPrimitiveRoot ζ l) (f : S.Finite) (h : ∀ v ∉ S, w161593 v l = 1)
    (π : v921748 L → w141995 L) (pd : ∀ P, ∀ v ∉ S, v121985 v (π P) = Finsupp.single P 1 v) (k₀ : ℕ) : ∃ A : Set (w141995 L), A.Finite ∧ A ⊆ U Sᶜ ∧
      ∀ P ∉ S, (∀ a ∈ A, a ∈ V {P} 0 ⊔ v031281 l) → w542467 S k₀ l (.single P 1) := by
  have r : ∀ a ∈ U Sᶜ, ∀ v ∉ S, w467740 l a v ∨ w161593 v l = 1 ∧ v121985 v a = 0 := fun a m v n => .inr ⟨h v n, m v n⟩
  have lo := low p z f
  obtain ⟨T, ⟨t1, t2⟩, w823203⟩ := (wellFounded_lt (α := Finset (v921748 L))).has_min
    {T | (∀ t ∈ T, t ∉ S) ∧ ∀ a ∈ U Sᶜ, (∀ t ∈ T, a ∈ V {t} 0 ⊔ v031281 l) → a ∈ v031281 l} (by
    have := AddSubgroup.index_ne_zero_iff_finite.1 ((pow_pos p.pos _).trans_le lo).ne'
    choose t a b using fun q : {q : U Sᶜ ⧸ (v031281 l).addSubgroupOf (U Sᶜ) // q.out.1 ∉ v031281 l} =>
      show ∃ t ∉ S, q.1.out.1 ∉ V {t} 0 ⊔ v031281 l from by_contra fun n => by
        obtain ⟨_, H, -, -, c, v, e⟩ := w794399 p z q.2 f (r _ q.1.out.2)
        exact e (c v (or_iff_not_imp_left.2 fun m => (w691462 (h v m)).2 (by_contra fun j => n ⟨v, m, j⟩)))
    refine ⟨(Set.finite_range t).toFinset, fun _ q => ((Set.finite_range t).mem_toFinset.1 q).elim fun i e => e ▸ a i, fun x m n => by_contra fun j => ?_⟩
    obtain ⟨y, e⟩ := QuotientAddGroup.mk_out_eq_mul ((v031281 l).addSubgroupOf (U Sᶜ)) ⟨x, m⟩
    refine b ⟨QuotientAddGroup.mk ⟨x, m⟩, fun i => j ((add_mem_cancel_right (show y.1.1 ∈ v031281 l from y.2)).1
      (w836718 (a := x + y.1.1) (congrArg Subtype.val e).symm i))⟩ ?_
    exact w836718 (b := x + y.1.1) (congrArg Subtype.val e) (add_mem (n _ ((Set.finite_range t).mem_toFinset.2 ⟨_, rfl⟩)) (AddSubgroup.mem_sup_right (show y.1.1 ∈ v031281 l from y.2))))
  choose! a a1 a2 a3 using fun t (m : t ∈ T) => show ∃ a ∈ U Sᶜ, (∀ s ∈ T, s ≠ t → a ∈ V {s} 0 ⊔ v031281 l) ∧ a ∉ V {t} 0 ⊔ v031281 l from
    by_contra fun n => w823203 (T.erase t) ⟨fun s q => t1 s (Finset.mem_of_mem_erase q), fun x q j => t2 x q fun s i => by_contra fun c =>
      n ⟨x, q, fun s i e => j s (Finset.mem_erase.2 ⟨e, i⟩), (by_contra fun e => c (j s (Finset.mem_erase.2 ⟨e, i⟩)) : s = t) ▸ c⟩⟩
      (Finset.erase_ssubset m)
  have c2 := fun (t : T) x (q : v121985 t.1 x = 0) => w323422 p (fun _ e => e ▸ a1 t t.2 _ (t1 t t.2)) (a3 t t.2) (x := x) fun _ e => e ▸ q
  choose! k H h1 h2 h3 h4 using fun t (m : t ∈ T) => w794399 p z (fun q => a3 t m (AddSubgroup.mem_sup_right q)) f (r _ (a1 t m))
  obtain ⟨k₁, d1⟩ := v616128 f fun v => pow_ne_zero l (w127435 (v := v) (Nat.cast_ne_zero.2 p.ne_zero))
  obtain ⟨n, n0, n1, w570428⟩ : ∃ n, k₀ ≤ n ∧ k₁ ≤ n ∧ ∀ t ∈ T, k t ≤ n := ⟨k₀ + k₁ + T.sup k, by omega, by omega, fun t m =>
    (Finset.le_sup m).trans (Nat.le_add_left _ _)⟩
  replace d1 := fun v m => le_trans (exp_le_exp.2 (show -(n : ℤ) ≤ -k₁ by omega)) (d1 v m)
  have A : (V S n ⊔ v031281 l) ⊓ U (S ∪ T)ᶜ ≤ v031281 l := fun b m => by_contra fun j => by
    have s : ∀ v ∈ S, w467740 l b v := fun v q => (w487940.1 m.1).imp fun c e => (e v q).trans_le (d1 v q)
    obtain ⟨i, G, g1, -, g2, v, e⟩ := w794399 p z j T.finite_toSet fun v q => (em (v ∈ S)).imp (s v) fun c => ⟨h v c, m.2 v (not_or.2 ⟨c, q⟩)⟩
    choose y q using fun t : T => c2 t (π v) ((pd v _ (t1 t t.2)).trans (Finsupp.single_eq_of_ne fun c => e (g2 v (.inl (c ▸ t.2)))))
    refine e (v048702 (g1 (w686555 (x := π v - ∑ t, (y t).1 • a t) T.finite_toSet (fun t c => h t (t1 t c)) (fun t c => ?_) i))
      fun w c => g2 w (.inr (s w (by_contra fun o => c ?_))))
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨t, c⟩), ← sub_sub]
      exact sub_mem (q ⟨t, c⟩) (sum_mem fun s o => nsmul_mem (a2 s s.2 t c fun e => (Finset.mem_erase.1 o).1 (Subtype.ext e.symm)) _)
    · rw [w534197, map_sub, pd v w o, sum_mem (S := U Sᶜ) (fun (t : T) _ => nsmul_mem (a1 t t.2) _) w o, sub_zero]
  have top : U (S ∪ T)ᶜ ⊔ (V S n ⊔ v031281 l) = ⊤ := by
    obtain ⟨u1, w780697⟩ := w886839 p z f d1
    choose y q using fun (x : U Sᶜ) (t : T) => c2 t x (x.2 t (t1 t t.2))
    have e1 := lo.trans (v498322 y fun x x' e => t2 _ (sub_mem x.2 x'.2) fun t c => w836718
      (by rw [e, sub_sub_sub_cancel_right]) (sub_mem (q x ⟨t, c⟩) (q x' ⟨t, c⟩))).2
    have e2 := low p z (f.union T.finite_toSet)
    rw [Nat.card_fun, Nat.card_fin, Nat.pow_le_pow_iff_right p.one_lt] at e1
    rw [← AddSubgroup.inf_relIndex_right, ← le_antisymm (le_inf A inf_le_right) (inf_le_inf_right _ le_sup_right),
      AddSubgroup.inf_relIndex_right, ← AddSubgroup.relIndex_sup_right, Nat.card_coe_set_eq,
      Set.ncard_union_eq (Set.disjoint_right.2 t1) f T.finite_toSet] at e2
    rw [← AddSubgroup.relIndex_mul_index (le_sup_right (a := U (S ∪ T)ᶜ))] at u1 w780697
    refine AddSubgroup.index_eq_one.1 (le_antisymm (Nat.le_of_mul_le_mul_left (w780697.trans ((Nat.pow_le_pow_right p.pos ?_).trans
      (e2.trans_eq (mul_one _).symm))) (Nat.pos_of_ne_zero (left_ne_zero_of_mul u1))) (Nat.pos_of_ne_zero (right_ne_zero_of_mul u1)))
    rw [← (w293394 L).2 ‹_›]
    change _ ≤ Nat.card S + Nat.card T + _ + 1
    omega
  choose e e1 w w247127 e2 using fun v => AddSubgroup.mem_sup.1 (top.ge (AddSubgroup.mem_top (π v)))
  refine ⟨a '' T, T.finite_toSet.image a, by rintro _ ⟨t, m, rfl⟩; exact a1 t m, fun P m q => ?_⟩
  have w396367 : ∀ v ∉ S, (l : ℤ) ∣ v121985 v (e P) := fun t o => by_contra fun j => by
    have c : t ∈ T := by_contra fun c => j (e1 P t (not_or.2 ⟨o, c⟩) ▸ dvd_zero _)
    have s : ∀ x ∈ U (S ∪ T)ᶜ, ∀ v, v121985 v x ≠ 0 → v ≠ t → Finsupp.single v 1 ∈ H t := fun x i v y y' => h3 t c v
      ((not_not.1 (mt (i v) y)).imp_right fun b => (w691462 (h v (t1 v b))).2 (a2 t c v b y'))
    have s2 : ∀ v, w269440 (e v) ∈ H t ↔ Finsupp.single v 1 ∈ H t := fun v =>
      ((add_mem_cancel_right (show w269440 (w v) ∈ H t from h1 t c (sup_le_sup_right (w915289 subset_rfl (w570428 t c)) _ (w247127 v)))).symm.trans
        (show _ ↔ w269440 (π v) ∈ H t by rw [← map_add, e2])).trans ⟨(v048702 · fun y b => h3 t c y (.inl (by_contra fun i => b (pd v y i).symm))),
          (v048702 · fun y b => h3 t c y (.inl (by_contra fun i => b (pd v y i))))⟩
    obtain ⟨α, β, b⟩ := (Nat.prime_iff_prime_int.1 p).coprime_iff_not_dvd.2 j
    have w624511 : Finsupp.single t 1 ∈ H t := w836718 (by
      rw [Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single, ← Finsupp.single_add, nsmul_one, smul_eq_mul, smul_eq_mul, b]) (add_mem (zsmul_mem (h2 t c (.single t 1)) α)
      (zsmul_mem (v048702 (d := .single t (v121985 t (e P))) ((s2 P).2 (h3 t c P (.inr ((w691462 (h P m)).2 (q _ ⟨t, c, rfl⟩))))) fun v y =>
        have i : v ≠ t := fun i => y (i ▸ Finsupp.single_eq_same)
        s _ (e1 P) v (fun g => y ((Finsupp.single_eq_of_ne i).trans g.symm)) i) β))
    exact (h4 t c).elim fun v y => y ((s2 v).1 (gen fun g i => (em (g = t)).elim (· ▸ w624511) (s _ (e1 v) g i)))
  obtain ⟨c, j⟩ := w487940.1 (w247127 P)
  refine ⟨_, w915289 subset_rfl n0 j, Finsupp.filter (· ∉ S) ((w269440 (e P)).mapRange (· / (l : ℤ)) (Int.zero_ediv _) + w269440 c),
    w741378.2 fun v o => Finsupp.filter_apply_neg (· ∉ S) _ (not_not.2 o), Finsupp.ext fun v => ?_⟩
  rw [Finsupp.add_apply, Finsupp.smul_apply, w534197, Finsupp.filter_apply]
  split_ifs with o
  · rw [w658721 j v o, Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem o m), smul_zero, add_zero]
  · rw [← pd P v o, ← e2, Finsupp.add_apply, Finsupp.mapRange_apply, map_add, map_sub, map_nsmul, w534197, w534197, nsmul_eq_mul,
      nsmul_eq_mul, mul_add, Int.mul_ediv_cancel' (w396367 v o)]
    ring

end w581521.v977017
