import P.M20497

set_option autoImplicit false
noncomputable section
namespace w581521.w882884
open MvPowerSeries IsLocalRing w581521.w397618 w581521.v169275 w581521.v169275.P w581521.w243304
open w581521.w397618.w534253 hiding X ext
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {p j : ℕ} {e f : T.R} {w : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ : T.G}
  {s : ℂˣ} {Φ : w509195 T} {x y : T.X} {I : w529675 m} {τ : w213904 T}

theorem w219607 {σ : Type} [Finite σ] {E F : MvPowerSeries σ ℂ} (h : w387077 V E) (u : V.valuation (constantCoeff E) = 1) (k : w387077 V (E * F)) :
    w387077 V F := w841737 (w591423 u (map_mul constantCoeff E F ▸ k 0)) fun G a _ => ⟨E, by
  rw [sub_mul, mul_comm F]; exact w080399 (w054207 a h) k, u⟩
theorem w225268 {σ σ' : Type} {a : σ → MvPowerSeries σ' ℂ} (s : HasSubst a) (h : ∀ i, a i ∈ w557457 V σ') {F : MvPowerSeries σ ℂ}
    (k : w387077 V F) : subst a F ∈ w557457 V σ' := ⟨(w944203 s fun i => (h i).1).1 k, fun i d => by
  rw [coeff_pderiv, coeff_subst s]
  refine finsum_induction (fun z => V.valuation (z * (d i + 1)) < 1) (by simp)
    (fun _ _ u v => by rw [add_mul]; exact V.valuation.map_add_lt u v) fun n => ?_
  rw [smul_eq_mul, mul_assoc, ← coeff_pderiv]
  exact w582571 (k n) ((prod_mem (S := w557457 V σ') fun l _ => pow_mem (h l) _).2 i d)⟩
theorem w674535 {R L : Type} [CommRing R] [Field L] (f : R →+* L) (O : ValuationSubring L) (h : ∀ a, f a ∈ O) :
    ∃ (k : Type) (_ : Field k) (ρ : R →+* k), ∀ a, ρ a = 0 ↔ O.valuation (f a) < 1 :=
  ⟨_, _, (residue O).comp (f.codRestrict O h), fun _ => w768150 _⟩
theorem w063053 {R L : Type} [CommRing R] [Field L] (f : R →+* L) : ∃ (k : Type) (_ : Field k) (r : R →+* k) (i : k →+* L),
    i.comp r = f ∧ ∀ b, ∃ a a', b = r a / r a' :=
  ⟨_, _, f.codRestrict (Subfield.closure (f.range : Set L)) fun a => Subfield.subset_closure (f.mem_range_self a), Subfield.subtype _, rfl,
    fun b => by
      obtain ⟨_, u, _, v, z⟩ := Subfield.mem_closure_iff.1 b.2
      rw [Subring.closure_eq] at u v
      exact u.imp fun _ u => v.imp fun _ v => Subtype.ext (z.symm.trans (congrArg₂ _ u.symm v.symm))⟩
theorem w418024 (G : w161820 m V p) (h : f ∈ m.B V ⊥) (a : f ∈ T.v062926 m.Γ) : f ∈ m.A V ⊤ := G.2.elim fun _ ⟨_, _, k⟩ => k.2.v308409 a (w994386.1 h)
theorem w323681 (G : w161820 m V p) (u : m.v878938 V w) (h : ∀ γ ∈ m.Γ, T.ι (T.ρ γ f) ∈ w) : IsIntegral (m.A V ⊤) f := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨P, a, b, c⟩ := m.v294300 f
  exact v974137.T.w568820 _ a (fun n => G.v509008 u (c n).1 ((c n).2 (w.toSubring.comap T.ι) h)) b
theorem w538263 {q : w153377 m.Γ A} (n : q ≠ (1 : m.Γ)) : (q.out : T.G) ∉ A := fun h =>
  n (q.out_eq.symm.trans (QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using h)))
variable (m V A w e) in
structure v405171 : Prop where
  w648733 : m.v878938 V w
  lv : A ∈ T.Op ∧ A ≤ m.Γ
  mem : e ∈ m.B V A
  dg : ∃ k, T.v593690 k e
  one : w.valuation (T.ι e) = 1
  off : ∀ γ ∈ m.Γ, γ ∉ A → w.valuation (T.ι (T.ρ γ e)) < 1
theorem w070497.v709014 (d : w070497 m V w A) (u : m.v878938 V w) (o : A ∈ T.Op) (le : A ≤ m.Γ) : ∃ e, v405171 m V e w A := by
  classical
  have := w649621 (m := m) le_rfl o
  have := Fintype.ofFinite (w153377 m.Γ A)
  choose k θ a b c l using fun q : w153377 m.Γ A => show ∃ k, ∃ θ ∈ m.B V A, T.v593690 k θ ∧ w.valuation (T.ι θ) = 1 ∧
      ((q.out : T.G) ∉ A → w.valuation (T.ι (T.ρ q.out θ)) < 1) from by_contra fun n => n ⟨0, 1, one_mem _, by simpa using w185959 1, by simp,
    fun z => (z (d _ q.out.2 fun j f a b c => w891295 (w700898 u a) fun t => n ⟨j, f, a, b, t, fun _ => c⟩)).elim⟩
  refine ⟨∏ q, θ q, u, ⟨o, le⟩, prod_mem fun q _ => a q, ⟨_, w818543 _ fun q _ => b q⟩, by simp [c], fun γ r n => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ((⟨γ, r⟩ : m.Γ) : w153377 m.Γ A)), map_mul, map_mul]
  refine small (w647099 (m.w708764.1 (a _)).1 (⟨γ, r⟩ : m.Γ) ▸ l _ fun z => n ?_) (w700898 u (w697864 r (prod_mem fun q _ => a q)))
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨γ, r⟩
  exact (A.mul_mem_cancel_right (x := t.1.1) t.2).1 (by simpa [e] using z)
namespace v405171
variable (S : v405171 m V e w A) (G : w161820 m V p)
include S G
theorem w857491 (w733006 : w211167) (a : f ∈ T.v062926 A) (h : T.ι f ∈ w) : ∃ N : ℕ, e ^ N * f ∈ m.B V A := by
  obtain ⟨N, k⟩ := ((w733006 T m V p G).2.1 e).2.2 (m.w708764.1 S.mem).2
  obtain ⟨n, r⟩ := ((w733006 T m V p G).2.1 f).1
  have b : e ^ (N * n) * f ∈ T.v062926 A := (w409063 A).mul_mem ((w409063 A).pow_mem (m.w708764.1 S.mem).1 _) a
  refine ⟨N * n, m.w708764.2 ⟨b, w323681 G S.w648733 fun γ l => ?_⟩⟩
  by_cases c : γ ∈ A
  · rw [b γ c, map_mul, map_pow]; exact mul_mem (pow_mem (w097851 S.one) _) h
  have : (p : T.Ω) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  refine w613064.1 ?_
  convert mul_mem (pow_mem (w269440 ((map_pow (w601501 (T.ρ γ) w).valuation (T.ι e) N).trans_le (k _ (w489947 S.w648733 l) (w512988.2 (S.off γ l c))))) n) ((w489947 S.w648733 l).int r) using 1
  simp only [map_mul, map_pow, map_natCast, div_pow, pow_mul]; field_simp
theorem v749107 (k : m.w300491 V y) (u : V.valuation (T.ev y e) = 1) (l : γ ∈ m.Γ) (n : γ ∉ A) : V.valuation (T.ev y (T.ρ γ e)) < 1 := by
  rw [← w747653 u, ← map_mul]
  refine v509967 G S.w648733 (mul_mem (w858269 S.mem) (w697864 l S.mem)) (fun a b => ?_) k
  rw [map_mul, map_mul, ← w735624]
  by_cases c : a ∈ A
  exacts [w582571 (w700898 S.w648733 (w697864 b S.mem)) (S.off _ (mul_mem b l) fun z => n ((A.mul_mem_cancel_left c).1 z)),
    small (S.off a b c) (w700898 S.w648733 (w697864 (mul_mem b l) S.mem))]
theorem w583643 (w733006 : w211167) (w842588 : w256031) (c : w082618 m V y I τ) (u : V.valuation (T.ev y e) = 1) (a : f ∈ T.v062926 A) (h : T.ι f ∈ w) :
    w387077 V (τ f) ∧ (w.valuation (T.ι f) < 1 → w943200 V (τ f)) := by
  classical
  have := w649621 (m := m) le_rfl S.lv.1
  have := Fintype.ofFinite (w153377 m.Γ A)
  have t := c.2.2.1
  have h1 : ∀ f ∈ m.B V A, V.valuation (T.ev y f) = 1 → w387077 V (τ (e * f)) := fun f a v => by
    have b := neg_mem (mul_mem S.mem a)
    have v : V.valuation (T.ev y (e * f)) = 1 := by simp [u, v]
    refine w841737 (t _ ▸ w097851 v) fun F k l => ⟨∏ q ∈ Finset.univ.erase ((1 : m.Γ) : w153377 m.Γ A), (F + τ (T.ρ q.out (-(e * f)))), ?_, ?_⟩
    · rw [sub_eq_add_neg, ← map_neg, ← w701782 (H := m.Γ) (m.w708764.1 b).1, w701782 (H := m.Γ) (m.w708764.1 b).1]
      have := Polynomial.eval₂_finset_prod (τ : T.R →+* v071449 T ℂ) Finset.univ
        (fun q : w153377 m.Γ A => Polynomial.X + Polynomial.C (T.ρ q.out (-(e * f)))) F
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.coe_coe] at this
      rw [← Finset.mul_prod_erase _ (fun q : w153377 m.Γ A => F + τ _) (Finset.mem_univ ((1 : m.Γ) : w153377 m.Γ A)), w701782 (m.w708764.1 b).1] at this
      rw [← this, Polynomial.eval₂_eq_sum_range]
      refine w647310.2 (sum_mem fun n _ => mul_mem (w647310.1 ((w842588 T m V p G y).2 I τ c ⟨_, w418024 G ?_ (w184731 (m.w708764.1 b).1 n)⟩).1)
        (pow_mem (w647310.1 k) n))
      rw [show (∏ q : w153377 m.Γ A, _) = (∏ q : w153377 m.Γ A, (Polynomial.X + Polynomial.C (⟨_, w697864 q.out.2 b⟩ : m.B V ⊥))).map (m.B V ⊥).subtype by
        simp [Polynomial.map_prod], Polynomial.coeff_map]
      exact Subtype.property _
    · rw [map_prod, map_prod]
      refine Finset.prod_eq_one fun q n => w305471 v ?_
      rw [map_add, l, t, t, add_sub_cancel_left, map_neg, map_neg, Valuation.map_neg, map_mul, map_mul]
      exact small (S.v749107 G c.1 u q.out.2 (w538263 (Finset.ne_of_mem_erase n))) (w558391.w263381 c.1.1 (w697864 q.out.2 a))
  have h0 : w387077 V (τ e) := mul_one e ▸ h1 1 (one_mem _) (by simp)
  have h2 : ∀ (N : ℕ) f, w387077 V (τ (e ^ N * f)) → w387077 V (τ f) := fun N f k => w219607 (E := τ e ^ N) (w647310.2 (pow_mem (w647310.1 h0) N))
    (by simp [t, u]) (by simpa using k)
  have h3 : ∀ f ∈ T.v062926 A, T.ι f ∈ w → w387077 V (τ f) := fun f a h => by
    obtain ⟨N, k⟩ := S.w857491 G w733006 a h
    refine h2 N f (h2 1 _ ?_)
    rw [pow_one]
    by_cases v : V.valuation (T.ev y (e ^ N * f)) = 1
    · exact h1 _ k v
    · have := w080399 (h1 _ (add_mem k (one_mem _)) (w305471 (a := 1) (map_one _) (by
        rw [map_add, map_one, add_sub_cancel_right]; exact w891295 (w558391.w263381 c.1.1 k) v))) h0
      rwa [← map_sub, mul_add, mul_one, add_sub_cancel_right] at this
  refine ⟨h3 f a h, fun l => ?_⟩
  obtain ⟨b, w747348, w583709, w462446⟩ := w214090 G S.w648733 l
  rw [w462446, map_mul, AlgHom.commutes]
  exact w047662 (w611785 w747348) (h3 _ ((w409063 A).mul_mem ((w409063 A).algebraMap_mem _) a) w583709)
theorem v159054 (a : f ∈ m.B V A) : ∃ b ∈ m.A V ⊤, w.valuation (T.ι b - T.ι (e * f)) < 1 := by
  classical
  have := w649621 (m := m) le_rfl S.lv.1
  have := Fintype.ofFinite (w153377 m.Γ A)
  have b := mul_mem S.mem a
  refine ⟨_, w418024 G (sum_mem fun q _ => w697864 q.out.2 b) (w578470 (m.w708764.1 b).1), ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((1 : m.Γ) : w153377 m.Γ A)), w701782 (m.w708764.1 b).1, map_add, add_sub_cancel_left, map_sum]
  refine w.valuation.map_sum_lt one_ne_zero fun q n => ?_
  rw [map_mul, map_mul]
  exact small (S.off _ q.out.2 (w538263 (Finset.ne_of_mem_erase n))) (w700898 S.w648733 (w697864 q.out.2 a))
theorem w448229 (w962180 : w876214) (c : w082618 m V x I τ) (a : f ∈ m.B V A) (d : T.v593690 j f) : ∃ k, ∃ h ∈ m.A V ⊤, ∃ b ∈ m.A V ⊤, T.v593690 k h ∧
    V.valuation (T.ev x b) = 1 ∧ w.valuation (T.ι (b * f - h)) < 1 := by
  obtain ⟨L, _, ρ, w288486⟩ := w674535 (T.ι.comp (m.B V A).subtype) w fun a => w700898 S.w648733 a.2
  have w873201 : ∀ a b, ρ a = ρ b ↔ w.valuation (T.ι a.1 - T.ι b.1) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub, w288486, map_sub]; rfl
  obtain ⟨κ, _, r, i, e1, e2⟩ := w063053 (ρ.comp (Subring.inclusion (m.w152723 S.lv.2)))
  have w694113 : ∀ a, i (r a) = ρ ⟨a.1, m.w152723 S.lv.2 a.2⟩ := RingHom.congr_fun e1
  have R : w583508 r := ⟨fun a => by rw [← map_eq_zero i, w694113, w288486]; exact (S.w648733 a).2, e2⟩
  obtain ⟨u, u1, w780697⟩ := S.v159054 G a
  obtain ⟨v, v1, v2⟩ := S.v159054 G (one_mem _)
  have z : i (r ⟨u, u1⟩ / r ⟨v, v1⟩) = ρ ⟨f, a⟩ := by
    rw [map_div₀, w694113, w694113, (w873201 ⟨v, _⟩ (⟨e, S.mem⟩ * 1)).2 v2, (w873201 ⟨u, _⟩ (⟨e, S.mem⟩ * ⟨f, a⟩)).2 w780697, mul_one, map_mul,
      mul_div_cancel_left₀ _ fun z => ((w288486 ⟨e, S.mem⟩).1 z).ne S.one]
  obtain ⟨l, l1, w079641⟩ := c.2.1
  obtain ⟨N, h, k⟩ := w962180 T m m V p _ _ r r G G R R l l1 I ⟨_, w705612 G l I⟩ rfl (r ⟨u, u1⟩ / r ⟨v, v1⟩) fun O o _ _ => by
    letI := r.toAlgebra
    obtain ⟨P, w047994, w260135⟩ := (m.w708764.1 a).2
    refine v974137.T.w090660 (R := m.A V ⊤) ⟨P, w047994, (map_eq_zero i).1 ((Polynomial.hom_eval₂ P r i _).trans ?_)⟩ O o
    rw [z, e1, ← Polynomial.hom_eval₂, w288486, RingHom.comp_apply, Polynomial.hom_eval₂]
    exact (congrArg (fun y => w.valuation (T.ι y)) w260135).trans_lt (by simp)
  have b := pow_mem (w705612 G l I) (N + 1)
  obtain ⟨n, t⟩ := w570862 (T.ev x : T.R →+* ℂ) (fun n => m.w321603 c.1.1 _ (m.w022803 b n)) (by simp [w079641])
  refine ⟨_, _, m.w022803 h.2 (n + j), _, m.w022803 b n, w279595 _ _, t, ?_⟩
  have := grw S.w648733 (sub_mem (mul_mem (m.w152723 S.lv.2 b) a) (m.w152723 S.lv.2 h.2)) (by
    rw [map_sub]
    exact (w873201 (⟨_, m.w152723 S.lv.2 (w705612 G l I)⟩ ^ (N + 1) * ⟨f, a⟩) ⟨_, m.w152723 S.lv.2 h.2⟩).1 (by
      rw [map_mul, map_pow, ← z, ← w694113 h, ← k, map_mul, map_pow, w694113])) (n + j)
  rwa [co, map_sub T.w868153, Polynomial.coeff_sub, show (T.w868153 _).coeff _ = _ from w450368 d _ n] at this
end v405171
theorem w320906 (h : m.w300491 V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := let ⟨_, k, e⟩ := (w558391.w074953.1 h).2; (w558391.v928440 k).imp e
theorem w891690 {L : Type} [Field L] {O : ValuationSubring L} {a b a' b' : L} (p0 : p ≠ 0) (h : O.valuation (a * b ^ p - a' * b' ^ p) < 1)
    (u : a ∈ O) (v : b ∈ O) (u' : O.valuation a' = 1) (v' : O.valuation b' = 1) : O.valuation a = 1 ∧ O.valuation b = 1 :=
  (w262505 u (pow_mem v p) (w305471 (by simp [u', v']) h)).imp_right fun z => v482476 v fun n => ((map_pow O.valuation b p).trans_lt (pow_lt_one₀ zero_le n p0)).ne z
theorem w031609 (G : w161820 m V p) (b : w497977 s g Φ) (Y : Set T.X) (h : ∀ y ∈ Y, m.w300491 V y ∧ m.w300491 V (s • g • y) ∧
    ∀ i l : m.κ, V.valuation (T.ev y (v694194 p Φ i l)) < 1) (d : ∀ a : m.A V ⊤, (∀ y ∈ Y, V.valuation (T.ev y a.1) < 1) → a ∈ m.v657442 V ⊤) :
    ∃ w, w239205 m V p Φ w ∧ ∀ f ∈ m.B V ⊥, w.valuation (T.ι f) = 1 → ∃ y ∈ Y, V.valuation (T.ev y f) = 1 := by
  let C : Subring T.R := ⨅ y : Y, V.toSubring.comap (T.ev y.1 : T.R →+* ℂ)
  have c : ∀ {f}, f ∈ C ↔ ∀ y ∈ Y, T.ev y f ∈ V := Subring.mem_iInf.trans Subtype.forall
  let J : Ideal C :=
    { carrier := {f | ∀ y ∈ Y, V.valuation (T.ev y f.1) < 1}
      zero_mem' := fun y _ => by simp
      add_mem' := fun a b y k => by simpa using V.valuation.map_add_lt (a y k) (b y k)
      smul_mem' := fun a _ r y k => by simpa using w582571 (c.1 a.2 y k) (r y k) }
  have ⟨_, _, _, _, K⟩ := G.2
  have v := fun (a : m.A V ⊤) y k => m.w321603 (h y k).1.1 a.1 a.2
  let S : Submonoid C :=
    { carrier := {f | ∃ a ∉ m.v657442 V ⊤, ∀ y ∈ Y, V.valuation (T.ev y a.1) = 1 → V.valuation (T.ev y f.1) = 1}
      one_mem' := ⟨1, (Ideal.ne_top_iff_one _).1 K.w844389.ne_top, fun _ _ => id⟩
      mul_mem' := fun ⟨a, a1, a2⟩ ⟨b, w747348, w583709⟩ => ⟨a * b, K.w844389.mul_notMem a1 w747348, fun y k u => by
        have := w262505 (v a y k) (v b y k) (map_mul (T.ev y) _ _ ▸ u)
        simp [a2 y k this.1, w583709 y k this.2]⟩ }
  obtain ⟨q, _, w087246, w105579⟩ := J.exists_le_prime_disjoint S (Set.disjoint_left.2 fun f k ⟨a, a1, a2⟩ =>
    a1 (d a fun y l => w891295 (v a y l) fun z => (k y l).ne (a2 y l z)))
  obtain ⟨w, k⟩ := v974137.T.v485645 (f := T.ι.comp C.subtype) (w644635.comp Subtype.val_injective) q
  have u : m.v878938 V w := fun a => (k ⟨a, c.2 (v a)⟩).imp_right fun e => e.trans ⟨fun z => by_contra fun n =>
    Set.disjoint_left.1 w105579 z ⟨a, n, fun _ _ => id⟩, fun z => w087246 fun y l => w558391.w992355 (h y l).1.1 z⟩
  have φ : ∀ i, Φ (m.z i) ∈ C := fun i => c.2 fun y l => (b y _).symm ▸ (h y l).2.1.1 i
  obtain ⟨i, z⟩ := w539680 G u
  refine ⟨w, ⟨u, fun i => (k ⟨_, φ i⟩).1, ⟨i, v482476 (k ⟨_, φ i⟩).1 fun n => Set.disjoint_left.1 w105579 ((k ⟨_, φ i⟩).2.1 n)
    ⟨w470140 m V i, fun t => ((u _).2.2 t).ne z, fun y l t => ?_⟩⟩, fun i l => (k ⟨_, c.2 fun y t => w424625 ((h y t).2.2 i l)⟩).2.2
      (w087246 fun y t => (h y t).2.2 i l)⟩, fun f a t => by_contra fun n => ((k ⟨f, c.2 fun y l => w558391.w263381 (h y l).1.1 a⟩).2.2
        (w087246 fun y l => w891295 (w558391.w263381 (h y l).1.1 a) fun z => n ⟨y, l, z⟩)).ne t⟩
  obtain ⟨n, o⟩ := w320906 (h y l).2.1
  have := (h y l).2.2 i n
  simp only [map_sub, map_mul (T.ev y), map_pow (T.ev y)] at this
  exact (w891690 G.1.ne_zero this (c.1 (φ i) y l) ((h y l).1.1 n) ((b y _).symm ▸ o) t).1
theorem w773235 (G : w161820 m V p) (i : m.v463352 V m g) (u : m.v878938 V w) : m.v878938 V (w601501 (T.ρ g) w) := fun a => by
  have ⟨_, _, _, _, K⟩ := G.2
  have b : ∀ a : m.A V ⊤, T.ι a.1 ∈ w601501 (T.ρ g) w := fun a => w613064.2 (w700898 u ((i.1 _).2 (m.w152723 bot_le a.2)))
  refine ⟨b a, fun l => by_contra fun n => ?_, fun l => ?_⟩
  · obtain ⟨c, c1, c2, w915672⟩ := w214090 G u (w512988.1 l)
    obtain ⟨e, e1, e2, w694113⟩ := w029969 G bot_le u w308078 c2
    have c0 : c ≠ 0 := fun z => n (by rw [show a = 0 from Subtype.ext ((T.ρ g).injective (by simpa [z] using w915672))]; exact zero_mem _)
    have := w700898 u ((i.1 _).2 (w994386.2 (K.w733006 (f := T.ρ g⁻¹ (algebraMap w340002 T.R c⁻¹ * e)) fun v t => w591423 (t.v791575 n)
      (map_mul T.ι _ _ ▸ w700898 t ((i.1 _).1 (by rw [map_mul, v074746]; convert w694113 using 1; ring))))))
    have := small ((u.w246155 c).2 c1) this
    rw [v074746, ← map_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ c0, map_one, one_mul] at this
    exact this.ne e2
  · obtain ⟨q, -, k⟩ := v974137.T.v903378 (T.ι.comp (m.A V ⊤).subtype) _ b
    refine (k a).1 ((Ideal.span_le.2 ?_ : m.v657442 V ⊤ ≤ q) l)
    rintro a ⟨c, l, r⟩
    exact (k a).2 (w512988.2 (by rw [show (m.A V ⊤).subtype a = _ from r, AlgEquiv.commutes]; exact (u.w246155 c).2 l))
theorem w060802 (a : f ∈ T.v062926 A) (l : γ ∈ A) (x : T.X) : T.ev (γ • x) f = T.ev x f := (congrArg _ (a γ l).symm).trans (T.w231077 γ f x)
theorem w506150 (G : w161820 m V p) (c : w082618 m V x I τ) (l : γ ∈ m.Γ) : w082618 m V (γ • x) I (τ.comp (T.ρ γ⁻¹)) :=
  ⟨c.1.smul l, c.2.1.imp fun a k => ⟨k.1, (w060802 (m.w887954 (w705612 G a I)) l x).symm ▸ k.2⟩,
    fun f => (c.2.2.1 _).trans (by simpa using w001073 γ⁻¹ x f), fun b =>
      (congrArg τ (m.w053239 _ _ (inv_mem l))).trans ((w060802 (m.w053239 (I b)) l x).symm ▸ c.2.2.2 b)⟩

end w581521.w882884
