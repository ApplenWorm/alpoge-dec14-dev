import P.M82902
import P.M24552

set_option autoImplicit false
noncomputable section
namespace w581521.v169275.v445937
open w581521.w397618 w581521.w397618.w534253 w581521.v974137.T

theorem v159054 {G B : Type} [Group G] [Fintype G] [CommRing B] [MulSemiringAction G B] (Q : Ideal B) [hQ : Q.IsPrime]
    (n : (Nat.card G : B) ∉ Q) (t : B) (h : ∀ g : G, (∀ b, g • b ∈ Q ↔ b ∈ Q) → g • t - t ∈ Q) :
    ∃ a c : B, (∀ g : G, g • a = a) ∧ (∀ g : G, g • c = c) ∧ c ∉ Q ∧ c * t - a ∈ Q := by
  classical
  let D : Subgroup G :=
    { carrier := {g | ∀ b, g • b ∈ Q ↔ b ∈ Q}
      mul_mem' := fun {g g'} a a' b => by rw [mul_smul, a, a']
      one_mem' := fun b => by rw [one_smul]
      inv_mem' := fun {g} a b => by rw [← a, smul_inv_smul] }
  have ex : ∀ g : G, ∃ u, u ∉ Q ∧ (g ∉ D → g • u ∈ Q) := fun g => by
    by_cases k : g ∈ D
    · exact ⟨1, (Ideal.ne_top_iff_one Q).1 hQ.ne_top, fun k' => (k' k).elim⟩
    by_contra z
    have w617143 : ∀ b, g • b ∈ Q → b ∈ Q := fun b a => by_contra fun a' => z ⟨b, a', fun _ => a⟩
    have w020316 : ∀ (j : ℕ) b, g ^ j • b ∈ Q → b ∈ Q := fun j => by
      induction j with
      | zero => intro b a; rwa [pow_zero, one_smul] at a
      | succ j ih => intro b a; rw [pow_succ', mul_smul] at a; exact ih b (w617143 _ a)
    refine k fun b => ⟨w617143 b, fun a => w020316 (orderOf g - 1) _ ?_⟩
    rwa [← mul_smul, ← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one, one_smul]
  choose u u1 w780697 using ex
  have w951349 : ∀ {ι : Type} [Fintype ι] (f : ι → B), (∀ i, f i ∉ Q) → ∏ i, f i ∉ Q := fun f k a =>
    let ⟨i, _, b⟩ := Ideal.IsPrime.prod_mem_iff.1 a; k i b
  let v : B := ∏ δ : D, δ.1 • ∏ g, u g
  have v0 : v ∉ Q := w951349 _ fun δ k => w951349 u u1 ((δ.2 _).1 k)
  have v1 : ∀ g ∈ D, g • v = v := fun g k => by
    rw [Finset.smul_prod']
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨g, k⟩ : D)) _ _ fun δ => (mul_smul _ _ _).symm
  have v2 : ∀ g, g ∉ D → g • v ∈ Q := fun g k => by
    rw [Finset.smul_prod']
    refine Ideal.IsPrime.prod_mem_iff.2 ⟨1, Finset.mem_univ _, ?_⟩
    rw [OneMemClass.coe_one, one_smul, Finset.smul_prod']
    exact Ideal.IsPrime.prod_mem_iff.2 ⟨g, Finset.mem_univ _, w780697 g k⟩
  have w136914 : ∀ (b : B) (g : G), g • ∑ g' : G, g' • b = ∑ g' : G, g' • b := fun b g => by
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun δ => (mul_smul _ _ _).symm
  refine ⟨∑ g : G, g • (v * t), ∑ g : G, g • v, w136914 _, w136914 _, fun k => ?_, ?_⟩
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ D),
      Q.add_mem_iff_left (sum_mem fun g a => v2 g (Finset.mem_filter.1 a).2),
      Finset.sum_congr rfl fun g a => v1 g (Finset.mem_filter.1 a).2, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card] at k
    obtain ⟨j, e⟩ := D.card_subgroup_dvd_card
    exact n (by rw [e, Nat.cast_mul]; exact Q.mul_mem_right _ ((hQ.mem_or_mem k).resolve_right v0))
  · rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine sum_mem fun g _ => ?_
    rw [smul_mul', ← mul_sub]
    by_cases k : g ∈ D
    · exact Q.mul_mem_left _ (by rw [← neg_sub]; exact neg_mem (h g k))
    · exact Q.mul_mem_right _ (v2 g k)

variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} {A : Subgroup T.G}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {p : ℕ}

theorem v929462 (h : m.w767388 V K π s p) (hp : p.Prime) (u : m.v878938 V w) (l : m.v080436 A) (n : ¬ p ∣ A.relIndex m.Γ) (t : m.B V A)
    {f f' : T.R} (a : f ∈ T.v062926 m.Γ) (a' : f' ∈ T.v062926 m.Γ) (w085608 : f' ≠ 0) (k : w.valuation (T.ι t.1 ^ p - T.ι f / T.ι f') < 1) :
    ∃ b ∈ T.v062926 m.Γ, ∃ c ∈ T.v062926 m.Γ, w.valuation (T.ι t.1 - T.ι b / T.ι c) < 1 := by
  obtain ⟨G, _, _, _, q, qs, -, cd, ac⟩ := l.v738330 V
  obtain ⟨Q, hQ, mQ⟩ := u.w481399 A
  have w812121 : ∀ b : m.B V A, T.ι b.1 ∈ w := fun b => u.int (m.w708764.1 b.2).2
  have w132485 : (p : m.B V A) ∈ Q := (mQ _).2 (by simpa using (u.w246155 (p : w340002)).2 (by simpa using h.w420516.1))
  have w824767 : (Nat.card G : m.B V A) ∉ Q := fun z => by
    obtain ⟨x, y, e⟩ := Nat.Coprime.cast (R := m.B V A) ((hp.coprime_iff_not_dvd (n := Nat.card G)).2 (cd ▸ n))
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 (e ▸ add_mem (Q.mul_mem_left _ w132485) (Q.mul_mem_left _ z)))
  obtain ⟨c, hc, r, hr, c1, e⟩ := h.v807956 le_rfl u a a' w085608 (by
    have := sub_mem (pow_mem (w812121 t) p) ((w.valuation_le_one_iff _).1 k.le)
    rwa [sub_sub_cancel] at this)
  have up : ∀ y ∈ m.B V m.Γ, ∃ y' : m.B V A, y'.1 = y ∧ ∀ g : G, g • y' = y' := fun y z =>
    ⟨⟨y, m.w708764.2 ⟨fun g x => (m.w708764.1 z).1 g (l.le x), (m.w708764.1 z).2⟩⟩, rfl, fun g => by
      obtain ⟨g, rfl⟩ := qs g
      rw [ac]; exact Subtype.ext ((m.w708764.1 z).1 g g.2)⟩
  obtain ⟨c, rfl, c2⟩ := up c hc
  obtain ⟨r, rfl, r2⟩ := up r hr
  have i0 : T.ι f' ≠ 0 := (map_ne_zero_iff _ w644635).2 w085608
  have w456038 : c * t ^ p - r ∈ Q := (mQ _).2 (by
    have e' := congrArg T.ι e
    rw [map_mul, map_mul] at e'
    have : T.ι (c * t ^ p - r).1 = T.ι c.1 * (T.ι t.1 ^ p - T.ι f / T.ι f') := by
      rw [mul_sub, ← mul_div_assoc, e', mul_div_cancel_right₀ _ i0]; simp
    rwa [this, map_mul, c1, one_mul])
  obtain ⟨b, d, w583709, d2, d0, w475049⟩ := v159054 Q w824767 t fun g z => by
    have w475049 := (z _).2 w456038
    rw [smul_sub, smul_mul', smul_pow', c2, r2] at w475049
    have w303567 := sub_mem w475049 w456038
    rw [sub_sub_sub_cancel_right, ← mul_sub] at w303567
    have w824431 := (hQ.mem_or_mem w303567).resolve_left fun y => ((mQ _).1 y).ne c1
    have w353047 : (p : m.B V A) ∣ (g • t - t + t) ^ p - (g • t - t) ^ p - t ^ p := by
      obtain ⟨y, e⟩ := exists_add_pow_prime_eq hp (g • t - t) t
      rw [e, add_assoc, add_sub_cancel_left, add_sub_cancel_left]
      simp only [mul_assoc, dvd_mul_right]
    rw [sub_add_cancel] at w353047
    have w629055 := sub_mem w824431 (Q.mem_of_dvd w353047 w132485)
    exact hQ.mem_of_pow_mem p (by convert w629055 using 1; ring)
  have w807418 : ∀ y : m.B V A, (∀ g : G, g • y = y) → y.1 ∈ T.v062926 m.Γ := fun y z g x =>
    congrArg Subtype.val ((ac ⟨g, x⟩ y).symm.trans (z _))
  have d1 : w.valuation (T.ι d.1) = 1 := (w626910 w (w812121 d)).2 (mt (mQ d).2 d0)
  have d3 : T.ι d.1 ≠ 0 := fun z => by simp [z] at d1
  refine ⟨_, w807418 b w583709, _, w807418 d d2, ?_⟩
  have : T.ι t.1 - T.ι b.1 / T.ι d.1 = T.ι (d * t - b).1 / T.ι d.1 := by
    rw [eq_div_iff d3, sub_mul, div_mul_cancel₀ _ d3, mul_comm]; simp
  rw [this, map_div₀, d1, div_one]
  exact (mQ _).1 w475049

theorem w025572 (Φ : T.R ≃ₐ[w340002] T.R) {f : T.R} (a : f ∈ T.v062926 m.Γ) : T.ι (Φ f) ∈ w925012 T ⊤ (w476996 m Φ) :=
  m.w349825 (V := ⊤) (K := ⊤) (S := (w925012 T ⊤ (w476996 m Φ)).toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
    (fun c k => Subfield.subset_closure ⟨_, .inl ⟨c, ⟨k, trivial⟩, rfl⟩, congrArg T.ι (Φ.commutes c).symm⟩)
    (fun i => Subfield.subset_closure ⟨_, .inr ⟨i, rfl⟩, rfl⟩) (m.w903388 a)
theorem w227328 (Φ : T.R ≃ₐ[w340002] T.R) {y : T.Ω} (a : y ∈ w925012 T K (w476996 m Φ)) :
    ∃ f ∈ T.v062926 m.Γ, ∃ f' ∈ T.v062926 m.Γ, f' ≠ 0 ∧ y = T.ι (Φ f) / T.ι (Φ f') := by
  obtain ⟨b, hb, c, hc, rfl⟩ := Subfield.mem_closure_iff.1 a
  have le : Subring.closure (T.ι '' ((T.w220534 ⊤ K : Set T.R) ∪ w476996 m Φ)) ≤ (w409063 m.Γ).toSubring.map (T.ι.comp (Φ : T.R →+* T.R)) :=
    Subring.closure_le.2 (by
      rintro _ ⟨_, (⟨c, -, rfl⟩ | ⟨i, rfl⟩), rfl⟩
      exacts [⟨_, (w409063 m.Γ).algebraMap_mem c, congrArg T.ι (Φ.commutes c)⟩, ⟨_, m.w053239 i, rfl⟩])
  obtain ⟨f, k, rfl⟩ := le hb
  obtain ⟨f', k', rfl⟩ := le hc
  by_cases z : f' = 0
  · exact ⟨0, (w409063 m.Γ).zero_mem, 1, (w409063 m.Γ).one_mem, one_ne_zero, by simp [z]⟩
  · exact ⟨f, k, f', k', z, rfl⟩

theorem v964276 (ins : w569763) (w499190 : w681056) : w642110 := by
  intro T m m' V p s g Φ x cr sl N o w962180 w391106
  by_contra n
  obtain ⟨w674330, w399631, w514551⟩ := ins T m m' V p s g Φ cr
  obtain ⟨w, u', w617143⟩ := w514551 x sl
  obtain ⟨u, w553964⟩ := w399631 w u' w617143
  obtain ⟨hp, K, π, s', -, h⟩ := cr.w113447.2.2.1
  have l : m'.v080436 (N ⊓ m'.Γ) := ⟨(T.up N o).2.1 _ m'.op.1, inf_le_right, by rwa [Subgroup.inf_subgroupOf_right]⟩
  have pb : ∀ y f, T.ev y (Φ.symm f) = T.ev (g⁻¹ • s⁻¹ • y) f := fun y f => by
    have := cr.pb.1 (g⁻¹ • s⁻¹ • y) (Φ.symm f)
    rw [Φ.apply_symm_apply, smul_inv_smul, smul_inv_smul] at this
    exact this.symm
  have fx : ∀ i, Φ.symm (m.z i) ∈ T.v062926 (N ⊓ m'.Γ) := fun i γ a => w652441 fun y => by
    rw [w001073, pb, pb]
    conv_rhs => rw [← m.w053239 i _ (w391106 γ a.1 a.2), w001073]
    rw [← T.w067924]
    simp only [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
  have ex : ∀ f, (T.ext Φ.toRingEquiv).toRingHom (T.ι f) = T.ι (Φ f) := fun f => w584038 _ f
  obtain ⟨K₁, π₁, r₁, -⟩ := w499190.1 T V p _ hp h.w420516.1 w553964 0 Fin.elim0 Fin.elim0 fun i => i.elim0
  have H : ∀ i, ∃ y ∈ w925012 T ⊤ (w476996 m' Φ), w.valuation (T.ι (m.z i) - y) < 1 := fun i => by
    obtain ⟨a, ha, k⟩ := r₁.2.1 (T.ι (m.z i)) (Subfield.subset_closure ⟨_, .inr (.inr ⟨i, rfl⟩), rfl⟩) (u (w470140 m V i)).1
    obtain ⟨f, hf, f', hf', w085608, rfl⟩ := w227328 Φ ha
    obtain ⟨b, hb, c, hc, k'⟩ := v929462 h hp u' l (by rwa [Subgroup.inf_relIndex_right]) ⟨_, m'.w708764.2 ⟨fx i, w674330 i⟩⟩ hf hf' w085608
      (by rwa [w601501, w308652, map_sub, map_pow, map_div₀, ex, ex, ex, Φ.apply_symm_apply])
    rw [w601501, w308652, map_sub, map_div₀, ex, ex, ex, Φ.apply_symm_apply] at k'
    exact ⟨_, div_mem (w025572 Φ hb) (w025572 Φ hc), k'⟩
  choose y w223984 y2 using H
  obtain ⟨K₂, π₂, r₂, w501625⟩ := w499190.1 T V p _ hp h.w420516.1 w553964 _ (fun _ => w476996 m' Φ) (fun j => y ((Fintype.equivFin m.κ).symm j))
    fun j => w223984 _
  obtain ⟨b, hb⟩ := r₂.2.2
  exact (y2 b).not_ge (hb _ (by simpa using w501625 (Fintype.equivFin m.κ b)))

end w581521.v169275.v445937
