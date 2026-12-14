import P.M31453

namespace w439130.v240138.w494713
open w563048.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

def v957874 (x : L) (t e : K) : L := (x - algebraMap K L t) / algebraMap K L e

def Flat (x : L) (T : Finset K) (O : Subring L) : Prop := ∀ t ∈ T, ∃ e, w883243 O (v957874 x t e)

variable {x f y : L} {T : Finset K} {a t e e' : K}

theorem w626910 {U : ValuationSubring L} : w883243 U.toSubring y ↔ U.valuation y = 1 := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    have a1 := (U.valuation_le_one_iff y).2 h1
    have a2 := (U.valuation_le_one_iff y⁻¹).2 h2
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h0))] at a2
    exact le_antisymm a1 a2
  · intro h
    exact ⟨fun z => by simp [z] at h, (U.valuation_le_one_iff y).1 h.le,
      (U.valuation_le_one_iff y⁻¹).1 (by simp [h])⟩

theorem w505663 {O O' : Subring L} (h : O ≤ O') (u : w883243 O y) : w883243 O' y := ⟨u.1, h u.2.1, h u.2.2⟩

theorem Flat.mono {O O' : Subring L} (h : O ≤ O') (u : Flat x T O) : Flat x T O' :=
  fun t ht => (u t ht).imp fun _ => w505663 h

theorem w159714 (h : v957874 x t e ≠ 0) : x - algebraMap K L t ≠ 0 ∧ algebraMap K L e ≠ 0 := by
  simpa only [v957874, div_ne_zero_iff] using h

theorem w004690 (x : L) (a t : K) (he : e ≠ 0) (e' : K) :
    v957874 x t e' = v957874 x a e * algebraMap K L (e / e') + algebraMap K L ((a - t) / e') := by
  have : algebraMap K L e ≠ 0 := (map_ne_zero _).2 he
  simp only [v957874, map_div₀, map_sub]
  rw [div_mul_div_cancel₀ this, ← add_div, sub_add_sub_cancel]

theorem w093494 {U V : ValuationSubring L} (hU : w652623 W U) (hV : w652623 W V) (h : U.toSubring ≤ V.toSubring)
    (h1 : w883243 V.toSubring (v957874 x t e)) (h2 : w883243 U.toSubring (v957874 x t e')) :
    w883243 U.toSubring (v957874 x t e) := by
  obtain ⟨n1, w570428⟩ := w159714 h1.1
  have w074350 := (w159714 h2.1).2
  have c1 : algebraMap K L (e' / e) = v957874 x t e * (v957874 x t e')⁻¹ := by
    simp only [v957874, map_div₀]; field_simp
  have c2 : algebraMap K L (e / e') = (v957874 x t e)⁻¹ * v957874 x t e' := by
    simp only [v957874, map_div₀]; field_simp
  have d1 : algebraMap K L (e' / e) ∈ U.toSubring := (hU _).2 ((hV _).1 (c1 ▸ mul_mem h1.2.1 (h h2.2.2)))
  have d2 : algebraMap K L (e / e') ∈ U.toSubring := (hU _).2 ((hV _).1 (c2 ▸ mul_mem h1.2.2 (h h2.2.1)))
  refine ⟨h1.1, ?_, ?_⟩
  · simpa only [c1, inv_mul_cancel_right₀ h2.1] using mul_mem d1 h2.2.1
  · simpa only [c2, mul_inv_cancel_right₀ h2.1] using mul_mem d2 h2.2.2

theorem w188206 {V : ValuationSubring L} (h : w492574 K V y) : V.valuation y = 1 :=
  le_antisymm ((V.valuation_le_one_iff y).2 h.1) (by simpa using h.2 0)

theorem w929098 {V : ValuationSubring L} (h : w492574 K V (v957874 x a e)) : e ≠ 0 :=
  (map_ne_zero _).1 (w159714 (w626910.2 (w188206 h)).1).2

theorem w290733 {V : ValuationSubring L} (hV : w652623 W V) (h : w492574 K V (v957874 x a e)) (m : v957874 x t e' ∈ V) :
    e / e' ∈ W ∧ (a - t) / e' ∈ W := by
  have e0 := w929098 h
  have n : algebraMap K L e ≠ 0 := (map_ne_zero _).2 e0
  have k : v957874 x t e' = (v957874 x a e - algebraMap K L ((t - a) / e)) * algebraMap K L (e / e') := by
    simp only [v957874, map_div₀, map_sub]
    rw [← sub_div, div_mul_div_cancel₀ n, sub_sub_sub_cancel_right]
  have m1 : algebraMap K L (e / e') ∈ V := by
    rw [← V.valuation_le_one_iff] at m ⊢
    rw [k, map_mul] at m
    exact (le_mul_of_one_le_left' (h.2 _)).trans m
  refine ⟨(hV _).1 m1, (hV _).1 ?_⟩
  have := sub_mem m (mul_mem h.1 m1)
  rwa [w004690 x a t e0 e', add_sub_cancel_left] at this

theorem w428249 (U : ValuationSubring L) (ha : a ∈ W) : algebraMap K L a ∈ v807956 W f U := by
  have k : ∀ φ : L, ∀ z ∈ gen W.toSubring {φ}, z ∈ w163803 W.toSubring φ := fun φ z hz =>
    w832222.2 (isIntegral_algebraMap (x := (⟨z, hz⟩ : gen W.toSubring {φ})))
  obtain ⟨φ, p1, p2⟩ : ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U :=
    (U.mem_or_inv_mem f).elim (fun h => ⟨_, .inl rfl, h⟩) fun h => ⟨_, .inr rfl, h⟩
  exact Subring.subset_closure ⟨φ, p1, p2, 1, one_mem _, map_one _, by
    rw [one_mul]; exact k _ _ (w394308 ha)⟩

variable [IsAlgClosed K] [w523590 K L]

omit [IsAlgClosed K] [w523590 K L] in
theorem w827733 (Q : v921748 K L) (h : ¬ (1 < Q.1 x ∨ Q.ev x ∈ T)) (ht : t ∈ T) (he : e ≠ 0) : Q.1 (v957874 x t e) = 1 := by
  rw [v957874, map_div₀, Q.2.2 e he, div_one]
  rw [not_or, not_lt] at h
  refine le_antisymm ((Q.1.map_sub _ _).trans (max_le h.1 (w425345 Q t))) (not_lt.1 fun c => h.2 ?_)
  rwa [Q.w362701 c]

theorem w841226 (hx : Transcendental K x) (T : Finset K) :
    ∃ A : Finset (v921748 K L), ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T := by
  have : {P : v921748 K L | 1 < P.1 x ∨ P.ev x ∈ T}.Finite :=
    (w178913 hx (T.finite_toSet.insert 0)).subset fun P hP => hP.imp P.w694623 id
  exact ⟨this.toFinset, fun P => this.mem_toFinset⟩

variable [CharZero K] (h : w298520) (hq : ∀ q : ℚ, (q : K) ∈ W)
include h hq

theorem w624591 (b : v782116 L W) : b.ring.toSubring ≤ b.1.V.toSubring := fun y hy =>
  ((((h.basic K L W hq).2.2.2.1 b).2 y).2.1.1 hy).1

theorem w532581 (b : v782116 L W) (hy : b.1.V.valuation y = 1) :
    w883243 b.ring.toSubring y ↔ b.2.1 (b.1.v040221 y) = 1 := by
  obtain ⟨-, w456038, w475049⟩ := ((h.basic K L W hq).2.2.2.1 b).2 y
  have m := (b.1.V.valuation_le_one_iff y).1 hy.le
  rw [w626910, eq_iff_le_not_lt, eq_iff_le_not_lt, w475049, ValuationSubring.valuation_le_one_iff, w456038]
  simp only [m, true_and]

theorem w130503 (hx : Transcendental K x) (V : v005280 L W) (t : K) : ∃ e, V.V.valuation (v957874 x t e) = 1 := by
  obtain ⟨e, he⟩ := ((h.basic K L W hq).2.2.1 V).2.1 (x - algebraMap K L t)
  refine ⟨e, ?_⟩
  rw [v957874, map_div₀, ← he, div_self ((map_ne_zero _).2 (sub_ne_zero.2 fun c => w148549.1 hx ⟨t, c.symm⟩))]

theorem w482152 (hx : Transcendental K x) (T : Finset K) (V : v005280 L W) :
    ∃ S : Finset (v921748 (ResidueField W) V.v760515), ∀ P, P ∈ S ↔ ¬ Flat x T (v782116.ring ⟨V, P⟩).toSubring := by
  obtain ⟨w674330, -, w399631, -⟩ := h.basic K L W hq
  have w514551 := (w399631 V).1
  choose e he using w130503 h hq hx V
  have : {P : v921748 (ResidueField W) V.v760515 | ¬ Flat x T (v782116.ring ⟨V, P⟩).toSubring}.Finite := by
    refine (T.finite_toSet.biUnion fun t _ => v926655 (k := ResidueField W) (V.w341591.2 (he t))).subset
      fun P hP => by_contra fun c => hP fun t ht => ⟨e t, (w532581 h hq ⟨V, P⟩ (he t)).2 (by_contra fun n => c ?_)⟩
    exact Set.mem_biUnion ht n
  exact ⟨this.toFinset, fun P => this.mem_toFinset⟩

theorem w696275 (b : v782116 L W) (ht : t ∈ T) (h1 : b.1.V.valuation (v957874 x t e) = 1)
    (h2 : b.2.1 (b.1.v040221 (v957874 x t e)) ≠ 1) : ¬ Flat x T b.ring.toSubring := fun c => by
  obtain ⟨e', u⟩ := c t ht
  exact h2 ((w532581 h hq b h1).1
    (w093494 ((h.basic K L W hq).2.2.2.1 b).1 b.1.above (w624591 h hq b) (w626910.2 h1) u))

theorem w266227 (hT : T.Nonempty) (Q : v921748 K L) (hQ : 1 < Q.1 x ∨ Q.ev x ∈ T) :
    ¬ Flat x T (w404988 W Q).toSubring := fun c => by
  have k := ((h.basic K L W hq).2.2.2.2 Q).2
  have one : ∀ t ∈ T, Q.1 (x - algebraMap K L t) = 1 := fun t ht => by
    obtain ⟨e, u0, u1, w780697⟩ := c t ht
    have a1 := ((k _).2.1.1 u1).1
    have a2 := ((k _).2.1.1 w780697).1
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u0))] at a2
    have := le_antisymm a1 a2
    rwa [v957874, map_div₀, Q.2.2 e ((map_ne_zero _).1 (w159714 u0).2), div_one] at this
  obtain ⟨t, ht⟩ := hT
  have le : Q.1 x ≤ 1 := by
    simpa using (Q.1.map_add (x - algebraMap K L t) (algebraMap K L t)).trans (max_le (one t ht).le (w425345 Q t))
  exact (Q.w350113 le).ne (one _ (hQ.resolve_left le.not_gt))

theorem w397970 (hf : Transcendental K f) (b : v782116 L W) (ha : a ∈ T) (hm : w492574 K b.1.V (v957874 x a e))
    (ho : v957874 x a e ∈ b.v807956 f ∨ (v957874 x a e)⁻¹ ∈ b.v807956 f) (c : Flat x T b.ring.toSubring) : Flat x T (b.v807956 f) := by
  have hb := ((h.basic K L W hq).2.2.2.1 b).1
  have k := (h.w868155 K L W hq f hf b.ring hb).2.2.2.1
  obtain ⟨e₀, u₀⟩ := c a ha
  have u := w626910.1 (w093494 hb b.1.above (w624591 h hq b) (w626910.2 (w188206 hm)) u₀)
  have z : v957874 x a e ∈ b.v807956 f := ho.elim id fun i => by
    simpa only [inv_inv, v782116.v807956] using k _ i (by simp [u])
  intro t ht
  obtain ⟨e', u'⟩ := c t ht
  obtain ⟨g1, g2⟩ := w290733 b.1.above hm (w624591 h hq b u'.2.1)
  have m : v957874 x t e' ∈ b.v807956 f := by
    rw [w004690 x a t (w929098 hm) e']
    exact add_mem (mul_mem z (w428249 _ g1)) (w428249 _ g2)
  exact ⟨e', u'.1, m, k _ m (w626910.1 u')⟩

theorem w985267 (hx : Transcendental K x) (hf : Transcendental K f) (b : v782116 L W)
    (h1 : ∀ b' : v782116 L W, b'.1 ∈ w037300 W f → b'.v807956 f = b.v807956 f → b' = b)
    (h2 : ∀ Q : v921748 K L, v807956 W f (w404988 W Q) = b.v807956 f → ¬ (1 < Q.1 x ∨ Q.ev x ∈ T)) : Flat x T b.ring.toSubring := by
  obtain ⟨hb, hb'⟩ := (h.basic K L W hq).2.2.2.1 b
  refine Flat.mono (h.w868155 K L W hq f hf b.ring hb).2.2.1 fun t ht => ?_
  obtain ⟨e, he⟩ := w130503 h hq hx b.1 t
  have u := w626910.2 he
  have e0 : e ≠ 0 := (map_ne_zero _).1 (w159714 u.1).2
  have k := h.locality K L W hq f hf b.ring hb (hb' f).1
  refine ⟨e, u.1, k _ (fun b' a1 a2 => ?_) fun Q a => ?_, k _ (fun b' a1 a2 => ?_) fun Q a => ?_⟩
  · rw [h1 b' a1 a2]; exact u.2.1
  · exact (w827733 Q (h2 Q a) ht e0).le
  · rw [h1 b' a1 a2]; exact u.2.2
  · rw [map_inv₀, w827733 Q (h2 Q a) ht e0, inv_one]

end w439130.v240138.w494713
