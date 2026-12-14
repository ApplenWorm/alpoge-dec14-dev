import P.M11405

set_option autoImplicit false
noncomputable section
namespace w581521.w476154.v372819
open w245920 Finset w328453
variable {p : ℕ} [Fact p.Prime] {u u' : w938593 p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {O : Subring ℂ} {s : ℂ →+* ℂ}
theorem v341924 (F : ℕ → Subfield ℂ) (w097175 : Monotone F) (al : ∀ j (x : ℂ), IsAlgebraic (F j) x) [Algebra.IsAlgebraic ↥(⨆ j, F j) ℂ]
    (b : Finset ℂ) : ∀ᶠ j in Filter.atTop, ∀ z ∈ Subfield.closure (F j ∪ b : Set ℂ), z ∈ ⨆ j, F j → z ∈ F j := by
  have q : ∀ c : ↥(⨆ j, F j), ∀ᶠ j in Filter.atTop, c.1 ∈ F j := fun c =>
    ((Subfield.mem_iSup_of_directed w097175.directed_le).1 c.2).elim fun i h => (Filter.eventually_ge_atTop i).mono fun j l => w097175 l h
  have le := le_iSup F
  generalize ⨆ j, F j = K at *
  let L := IntermediateField.adjoin K (b : Set ℂ)
  haveI : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let v := Module.finBasis K L
  have q' : ∀ z : L, ∀ᶠ j in Filter.atTop, ∀ i, (v.repr z i).1 ∈ F j := fun z => Filter.eventually_all.2 fun i => q _
  filter_upwards [q' 1, Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => q' (v i * v k),
    Filter.eventually_all.2 fun x : b => q' ⟨x, IntermediateField.subset_adjoin _ _ x.2⟩] with j h1 h2 h3 z m m'
  let A : Subalgebra (F j) ℂ :=
    { carrier := {z | ∃ y : L, y.1 = z ∧ ∀ i, (v.repr y i).1 ∈ F j}
      add_mem' := fun ⟨y, a, c⟩ ⟨y', a', c'⟩ => ⟨y + y', a ▸ a' ▸ rfl, fun i => by rw [map_add]; exact add_mem (c i) (c' i)⟩
      mul_mem' := fun ⟨y, a, c⟩ ⟨y', a', c'⟩ => ⟨y * y', a ▸ a' ▸ rfl, fun l => by
        rw [← v.sum_repr y, ← v.sum_repr y', sum_mul_sum]
        simp only [smul_mul_smul_comm, map_sum, map_smul, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul,
          AddSubmonoidClass.coe_finset_sum]
        exact sum_mem fun i _ => sum_mem fun k _ => mul_mem (mul_mem (c i) (c' k)) (h2 i k l)⟩
      algebraMap_mem' := fun c => ⟨(⟨c, le j c.2⟩ : K) • 1, mul_one _, fun i => by rw [map_smul]; exact mul_mem c.2 (h1 i)⟩ }
  obtain ⟨y, a, c⟩ := (Subfield.closure_le (t := (A.toIntermediateField fun x h =>
    A.inv_mem_of_algebraic (x := ⟨x, h⟩) (al j x)).toSubfield)).2 (by
      rintro x (h | h)
      exacts [A.algebraMap_mem ⟨x, h⟩, ⟨_, rfl, h3 ⟨x, h⟩⟩]) m
  obtain rfl : y = (⟨z, m'⟩ : K) • 1 := Subtype.ext (a.trans (mul_one z).symm)
  obtain ⟨i, w⟩ := Finsupp.ne_iff.1 (v.repr.map_ne_zero_iff.2 (one_ne_zero (α := L)))
  have := c i
  rw [map_smul] at this
  exact mul_div_cancel_right₀ z (fun y => w (Subtype.ext y) : (v.repr 1 i).1 ≠ 0) ▸ div_mem this (h1 i)
def v163401 {G : Type} [Group G] (k : G →* w509195) (S : Subring ℂ) (h : ∀ g, ∀ x ∈ S, k g x ∈ S) : G →* S ≃+* S :=
  .mk' (fun g => ⟨⟨fun x => ⟨_, h g _ x.2⟩, fun x => ⟨_, h g⁻¹ _ x.2⟩, fun x => Subtype.ext (show k g⁻¹ (k g x) = x by
    rw [map_inv]; exact (k g).symm_apply_apply _), fun x => Subtype.ext (show k g (k g⁻¹ x) = x by
      rw [map_inv]; exact (k g).apply_symm_apply _)⟩,
    fun _ _ => Subtype.ext (map_mul _ _ _), fun _ _ => Subtype.ext (map_add _ _ _)⟩) fun g g' =>
    RingEquiv.ext fun x => Subtype.ext (congrArg (· x.1) (map_mul k g g'))
def w882505 (p j : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p ^ j : ℕ))
theorem w621790 (j : ℕ) : IsPrimitiveRoot (w882505 p j) (p ^ j) := Complex.isPrimitiveRoot_exp _ (pp j).ne'
theorem w290336 (j : ℕ) : w882505 p (j + 1) ^ p = w882505 p j := by
  have := v958648 (p := p)
  rw [w882505, w882505, ← Complex.exp_nat_mul]
  congr 1; push_cast; field_simp; ring
theorem w344779 (σ : w509195) : w855840 σ (cyclotomicCharacter ℂ p σ) := fun i ζ h => by
  haveI : ∀ i, NeZero ((p ^ i : ℕ) : ℂ) := fun i => ⟨Nat.cast_ne_zero.2 (pp i).ne'⟩
  exact (cyclotomicCharacter.spec p σ ζ h).trans (congrArg _ (ZMod.val_cast_of_lt (PadicInt.appr_lt _ i)))
theorem w939778 {σ : w509195} {j : ℕ} : PadicInt.toZModPow j (cyclotomicCharacter ℂ p σ).1 = 1 ↔ σ (w882505 p j) = w882505 p j := by
  have o := w344779 (p := p) 1 j _ (w621790 j).pow_eq_one
  rw [map_one] at o
  rw [w344779 σ j _ (w621790 j).pow_eq_one, ← map_one (PadicInt.toZModPow (p := p) j)]
  exact ⟨fun h => (congrArg _ ((ZMod.val_cast_of_lt (PadicInt.appr_lt _ j)).symm.trans ((congrArg ZMod.val h).trans
    (ZMod.val_cast_of_lt (PadicInt.appr_lt _ j))))).trans o.symm, fun h => congrArg (Nat.cast : ℕ → ZMod (p ^ j))
      ((w621790 j).pow_inj (PadicInt.appr_lt _ _) (PadicInt.appr_lt _ _) (h.trans o))⟩
variable (u e t) in
def w413139 : Subgroup w509195 where
  carrier := w517287 u e t
  one_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  mul_mem' := fun {a _} h h' => ⟨fun f => (congrArg a (h'.1 f)).trans (h.1 f), fun f => (congrArg a (h'.2 f)).trans (h.2 f)⟩
  inv_mem' := fun {a} h => ⟨fun f => a.symm_apply_eq.2 (h.1 f).symm, fun f => a.symm_apply_eq.2 (h.2 f).symm⟩
variable (u e t) in
def w040329 : w413139 u e t →* ℤ_[p]ˣ := (cyclotomicCharacter ℂ p).comp (w413139 u e t).subtype
theorem w579291 {g : w413139 u e t} : g ∈ (w040329 u e t).ker ↔ ∀ j, g.1 (w882505 p j) = w882505 p j :=
  (Units.ext_iff.trans PadicInt.ext_of_toZModPow.symm).trans (forall_congr' fun j => by rw [← w939778, Units.val_one, map_one]; rfl)
abbrev w442744 (e : PowerSeries u.W →+* ℂ) (t : ℕ → ℂ) (j : ℕ) : Subfield ℂ := Subfield.closure (e.range ∪ {t j, w882505 p j} : Set ℂ)
theorem w480329 (h : w816339 u e t) : Monotone (w442744 e t) := monotone_nat_of_le_succ fun j => Subfield.closure_le.2 (by
  rintro _ (v | rfl | rfl)
  exacts [Subfield.subset_closure (.inl v), h.2 j ▸ pow_mem (Subfield.subset_closure (.inr (.inl rfl))) _,
    w290336 (p := p) j ▸ pow_mem (Subfield.subset_closure (.inr (.inr rfl))) _])
theorem w769427 {j : ℕ} {b : Finset ℂ} {g : w413139 u e t} (h : g.1 (w882505 p j) = w882505 p j) (h' : ∀ a ∈ b, g.1 a = a) {x : ℂ}
    (m : x ∈ Subfield.closure (w442744 e t j ∪ b : Set ℂ)) : g.1 x = x :=
  (Subfield.closure_le (t := g.1.toRingHom.eqLocusField (RingHom.id ℂ))).2 (Set.union_subset (Subfield.closure_le.2 (by
    rintro _ (⟨f, rfl⟩ | rfl | rfl)
    exacts [g.2.1 f, g.2.2 j, h])) h') m
theorem w412431 (a : w676963 u e O) (h : w816339 u e t) (b : Finset ℂ) {x : ℂ} (f : ∀ g ∈ (w040329 u e t).ker, (∀ a ∈ b, g.1 a = a) → g.1 x = x) :
    ∀ᶠ j in Filter.atTop, x ∈ Subfield.closure (w442744 e t j ∪ b : Set ℂ) := by
  have w097175 : Monotone fun j => Subfield.closure (w442744 e t j ∪ b : Set ℂ) := fun _ _ l =>
    Subfield.closure_mono (Set.union_subset_union_left _ (w480329 h l))
  obtain ⟨_, q⟩ := v144756 a _ w097175 fun f => Subfield.subset_closure (.inl (Subfield.subset_closure (.inl ⟨f, rfl⟩)))
  generalize (⨆ j, Subfield.closure (w442744 e t j ∪ b : Set ℂ)) = F at *
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) x).2 fun σ =>
    have k : ∀ j, ∀ z ∈ (e.range ∪ {t j, w882505 p j} : Set ℂ), σ z = z := fun j z m =>
      σ.commutes ⟨z, (q _).2 ⟨j, Subfield.subset_closure (.inl (Subfield.subset_closure m))⟩⟩
    f ⟨σ.toRingEquiv, fun f => k 0 _ (.inl ⟨f, rfl⟩), fun j => k j _ (.inr (.inl rfl))⟩ (w579291.2 fun j => k j _ (.inr (.inr rfl)))
      fun z m => σ.commutes ⟨z, (q _).2 ⟨0, Subfield.subset_closure (.inr m)⟩⟩
  exact ((q _).1 y.2).elim fun i m => (Filter.eventually_ge_atTop i).mono fun j l => w097175 l m
theorem w301840 (a : w676963 u e O) {u₀ : w938593 p} (s₀ : O →+* ℂ) (h : ∀ x : O, x.1 ∈ e.range → s₀ x ∈ u₀.W) (x : O) : u₀.v.ν (s₀ x) ≤ 1 := by
  have l : e.range ≤ O := fun y m => (a.int _).2 (isIntegral_algebraMap (x := (⟨y, m⟩ : e.range)))
  obtain ⟨f, m, z⟩ := (a.int _).1 x.2
  exact w856043 (s₀.comp (Subring.inclusion l)) (fun r => ((u₀.hW _).1 (h _ r.2)).2) ⟨f, m, by
    rw [← Polynomial.hom_eval₂, show Polynomial.eval₂ _ x f = 0 from Subtype.ext ((Polynomial.hom_eval₂ f _ O.subtype x).trans z),
      map_zero]⟩
theorem w042251 (a : w676963 u e O) (g : w043453 u e u' s) {x : ℂ} (m : x ∈ O) : u'.v.ν (s x) ≤ 1 :=
  w301840 a (s.comp O.subtype) (fun _ ⟨f, y⟩ => (congrArg s y ▸ (g f).1 :)) ⟨x, m⟩

open Classical in
theorem v072991 (w057762 : w491011) (fr : w021657) (sp : w973852) (h2 : 2 < p) (a : w676963 u e O) (h : w816339 u e t) (g1 : w043453 u e u' s) (g2 : ∀ j, s (t j) ∈ u'.K)
    (N : Subgroup (w413139 u e t)) [N.Normal] [N.FiniteIndex] (b : Finset ℂ) (w747348 : ∀ σ ∈ w517287 u e t, ∀ x ∈ b, σ x ∈ b)
    (w277002 : ∀ x ∈ b, x ∈ O) (w583709 : ∀ g ∈ N, ∀ x ∈ b, g.1 x = x) (w462446 : ∀ g ∈ (w040329 u e t).ker, g ∉ N → ∃ (m k : ℕ) (x y : Fin k → ℂ),
      (∀ i, x i ∈ b ∧ y i ∈ b) ∧ ∑ i, x i * (g.1 (y i) - y i) = (p : ℂ) ^ m) :
    ∃ (j n : ℕ) (x y : Fin (n + 1) → ℂ), (∀ w, (∃ i, w = x i ∨ w = y i) → w ∈ v522024 p O ∧ w ∈ Subfield.closure (w442744 e t j ∪ b : Set ℂ) ∧
      ∀ g ∈ (w040329 u e t).ker, u'.v.ν (s (g.1 w)) ≤ p) ∧ (∀ g ∈ (w040329 u e t).ker, ∑ i, x i * g.1 (y i) = if g ∈ N then 1 else 0) ∧
      ∑ᶠ c : (w040329 u e t).ker ⧸ N.subgroupOf (w040329 u e t).ker, c.out.1.1 (y 0) = 1 := by
  have w087246 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  generalize hH : (w040329 u e t).ker = H at w462446 ⊢
  have kf : ∀ g : H, ∀ j, g.1.1 (w882505 p j) = w882505 p j := fun g => w579291.1 (hH ▸ g.2)
  letI := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  have on : ∀ c : H ⧸ N.subgroupOf H, c ≠ 1 → c.out.1 ∉ N := fun c z m => z (c.out_eq'.symm.trans ((QuotientGroup.eq_one_iff _).2 m))
  obtain ⟨r, w575353, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (p : ℝ)⁻¹ ≤ r ^ #({1}ᶜ : Finset (H ⧸ N.subgroupOf H)) := by
    obtain ⟨r, l, m⟩ := ((((continuous_pow #({1}ᶜ : Finset (H ⧸ N.subgroupOf H))).tendsto' (1 : ℝ) 1 (one_pow _)).eventually_const_le
      (inv_lt_one_of_one_lt₀ w087246)).and (lt_mem_nhds one_pos)).exists_lt
    exact ⟨r, m.2, l, m.1⟩
  choose! z z0 w617143 w020316 using fun (c : H ⧸ N.subgroupOf H) (w : c ≠ 1) => sp p u e t O h2 a h u' s b r g1 g2 r1 w747348 _ c.out.1.2
    (MonoidHom.mem_ker.1 (hH ▸ c.out.2 : c.out.1 ∈ (w040329 u e t).ker) ▸ w344779 (p := p) c.out.1.1) (by
      obtain ⟨m, k, x, y, v, q⟩ := w462446 _ c.out.2 (on c w)
      by_contra! f
      exact pow_ne_zero m v958648 (q.symm.trans (sum_eq_zero fun i _ => by rw [f _ (v i).2, sub_self, mul_zero])))
  obtain ⟨_, -⟩ := v144756 a _ (w480329 h) fun f => Subfield.subset_closure (.inl ⟨f, rfl⟩)
  obtain ⟨j, w630743, w367541⟩ := ((v341924 _ (w480329 h) (fun j x => J.w068119 (RingHom.id ℂ) (fun _ m => Subfield.subset_closure (.inl m)) (a.alg x))
    b).and (Filter.eventually_all.2 fun c : {c : H ⧸ N.subgroupOf H // c ≠ 1} => w412431 a h b (x := z c) fun g v w =>
      w617143 c c.2 _ g.2 (MonoidHom.mem_ker.1 v ▸ w344779 (p := p) g.1) w)).exists
  obtain ⟨O', _, _, _, e', i', r'⟩ := w057762 p u e t O h2 a h j _ (w621790 j).pow_eq_one
  have le : e.range ≤ e'.range := fun x v => r'.ge (Subring.subset_closure (.inl v))
  obtain ⟨n, x, x0, li, w669737⟩ := (fr O' e' b i' fun x v => (w257358 le ((a.int _).1 (w277002 x v))).isAlgebraic).2
  have w723876 : e'.range ≤ O := r'.trans_le (w539601 a h j (w621790 j).pow_eq_one)
  have w785338 : ∀ y ∈ e'.range, y ∈ Subfield.closure (w442744 e t j ∪ b : Set ℂ) ∧ ∀ g : H, g.1.1 y = y := fun y v =>
    have w := Subfield.subring_closure_le _ (r'.le v)
    ⟨Subfield.subset_closure (.inl w), fun g => w769427 (b := ∅) (kf g j) nofun (Subfield.subset_closure (.inl w))⟩
  let S := O ⊓ (Subfield.closure (w442744 e t j ∪ b : Set ℂ)).toSubring
  replace w669737 : ∀ y, y ∈ Submodule.span e'.range (Set.range x) ↔ y ∈ S := fun y => (w669737 y).trans
    ⟨fun v => ⟨w274364 a (w257358 w723876 v.2), Subfield.closure_le.2 (Set.union_subset (fun y v => (w785338 y v).1) fun _ v =>
      Subfield.subset_closure (.inr v)) v.1⟩, fun v => ⟨Subfield.closure_le.2 (Set.union_subset (Subfield.closure_le.2 fun y v =>
        Subfield.subset_closure (.inl (r'.ge (Subring.subset_closure v)))) fun _ v => Subfield.subset_closure (.inr v)) v.2,
      w257358 le ((a.int _).1 v.1)⟩⟩
  let α : H ⧸ N.subgroupOf H →* S ≃+* S := QuotientGroup.lift _ (v163401 ((w413139 u e t).subtype.comp H.subtype) S fun g y v =>
    ⟨w329744 a g.1.2.1 v.1, (Subfield.closure_le (t := Subfield.comap g.1.1.toRingHom
      (Subfield.closure (w442744 e t j ∪ b : Set ℂ)))).2 (Set.union_subset (fun y w =>
      (congrArg (· ∈ Subfield.closure (w442744 e t j ∪ b : Set ℂ)) (w769427 (b := ∅) (kf g j) nofun (Subfield.subset_closure (.inl w)))).mpr (Subfield.subset_closure (.inl w)))
      fun y w => Subfield.subset_closure (.inr (w747348 _ g.1.2 y w))) v.2⟩) fun g v =>
    RingEquiv.ext fun y => Subtype.ext (w769427 (kf g j) (w583709 _ v) y.2.2)
  have w317976 : ∀ (g : H) y, (α g y).1 = g.1.1 y := fun _ _ => rfl
  have w321127 : ∀ c y, (α c y).1 = c.out.1.1 y := fun c y => by rw [← w317976, QuotientGroup.out_eq']
  have bs : ∀ y ∈ b, y ∈ S := fun y v => ⟨w277002 y v, Subfield.subset_closure (.inr v)⟩
  choose! m k w351761 w580876 v1 v2 using fun (c : H ⧸ N.subgroupOf H) (w : c ≠ 1) => w462446 _ c.out.2 (on c w)
  have : ∀ c, c ≠ 1 → ∃ d ∈ Ideal.span (Set.range fun y => α c y - y), r < u'.v.ν (s d.1) := fun c w =>
    ⟨_, Ideal.subset_span ⟨⟨z c, z0 c w, w367541 ⟨c, w⟩⟩, rfl⟩, (w020316 c w).trans_eq (congrArg (fun y => u'.v.ν (s (y - _))) (w321127 c ⟨z c, z0 c w, w367541 ⟨c, w⟩⟩).symm)⟩
  choose! d d1 d2 using this
  obtain ⟨Y, w223984, y2, w501625⟩ := v757872 α (fun i => ⟨x i, (w669737 _).1 (Submodule.subset_span ⟨i, rfl⟩)⟩) (Subtype.ext x0) (fun c f q i =>
    Subtype.ext (congrArg (fun z : e'.range => z.1) (Fintype.linearIndependent_iff.1 li (fun i => ⟨c i, r'.ge (v666667 w057762 fr h2 a h j
      (w621790 j).pow_eq_one (c i).2.1 (w630743 _ (c i).2.2 ((w412431 a h ∅ fun g v _ => congrArg Subtype.val
        (f i (⟨g, hH ▸ v⟩ : H))).exists.elim fun l w => le_iSup (w442744 e t) l (by simpa using w))))⟩)
      ((sum_congr rfl fun i _ => mul_comm _ _).trans ((map_sum S.subtype _ _).symm.trans (congrArg Subtype.val q))) i))) (fun y => by
    obtain ⟨c, q⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((w669737 y).2 y.2)
    exact ⟨fun i => ⟨c i, w723876 (c i).2, (w785338 _ (c i).2).1⟩, fun i g => Subtype.ext ((w321127 g _).trans ((w785338 _ (c i).2).2 _)),
      Subtype.ext ((map_sum S.subtype _ _).trans ((sum_congr rfl fun i _ => mul_comm _ _).trans q)).symm⟩) (fun c => p ^ m c) d (fun c w => ⟨by
    rw [show (p : S) ^ m c = ∑ i, ⟨_, bs _ (v1 c w i).1⟩ * (α c ⟨_, bs _ (v1 c w i).2⟩ - ⟨_, bs _ (v1 c w i).2⟩) from
      Subtype.ext (by simp [w321127, v2 c w])]
    exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩), d1 c w⟩) fun c g => by simp
  rw [prod_pow_eq_pow_sum] at w223984 y2 w501625
  generalize ∑ c ∈ {1}ᶜ, m c = M at w223984 y2 w501625
  have pm := pow_ne_zero M (v958648 (p := p))
  refine ⟨j, n, x, fun i => (Y i).1 / p ^ M, ?_, fun g v => ?_, ?_⟩
  · rintro _ ⟨i, rfl | rfl⟩
    · have := (w669737 _).1 (Submodule.subset_span ⟨i, rfl⟩)
      exact ⟨w537844 this.1, this.2, fun g _ => (w042251 a g1 (w329744 a g.2.1 this.1)).trans w087246.le⟩
    refine ⟨⟨M, (mul_div_cancel₀ _ pm).symm ▸ (Y i).2.1⟩, div_mem (Y i).2.2 (pow_mem (natCast_mem _ p) M), fun g v => ?_⟩
    obtain ⟨Z, q⟩ := w501625 (⟨g, v⟩ : H) i
    have l := w042251 a g1 Z.2.1
    rw [show Z.1 = (∏ c ∈ {1}ᶜ, (d c).1) * g.1 ((Y i).1 / p ^ M) by
      rw [map_div₀, map_pow, map_natCast, ← mul_div_assoc, eq_div_iff pm, mul_comm]
      simpa [w317976] using congrArg Subtype.val q.symm, map_mul, map_mul, map_prod, map_prod] at l
    rw [← inv_mul_le_one₀ (one_pos.trans w087246)]
    refine (mul_le_mul_of_nonneg_right (r2.trans ?_) (u'.v.ν.nonneg _)).trans l
    rw [← prod_const]
    gcongr with c w
    exact (d2 c (by simpa using w)).le
  · have := congrArg Subtype.val (w223984 (⟨g, v⟩ : H))
    simp only [map_div₀, map_pow, map_natCast, ← mul_div_assoc, ← sum_div, div_eq_iff pm]
    simpa [w317976, apply_ite Subtype.val, Subgroup.mem_subgroupOf] using this
  · simp only [finsum_eq_sum_of_fintype, map_div₀, map_pow, map_natCast, ← sum_div, div_eq_iff pm]
    simpa [w321127] using congrArg Subtype.val y2

end w581521.w476154.v372819
