import P.M79760

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w243304.P
open MvPowerSeries w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v169275 w581521.v169275.P w581521.v974137.T
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : w529675 m} {τ : w213904 T}
variable {w : ValuationSubring T.Ω} {y : T.X}

theorem w307423 {L : Type} [Field L] (O : ValuationSubring L) (hp : p.Prime) (lt : O.valuation p < 1) {a b : L} (ha : a ∈ O) (hb : b ∈ O)
    {e : ℕ} (h : O.valuation (a ^ p ^ e - b ^ p ^ e) < 1) : O.valuation (a - b) < 1 := by
  have k : ∀ a : O, IsLocalRing.residue O a = 0 ↔ O.valuation (a : L) < 1 := fun a =>
    (IsLocalRing.residue_eq_zero_iff _).trans (O.valuation_lt_one_iff _)
  haveI : CharP (IsLocalRing.ResidueField O) p :=
    (CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast (IsLocalRing.residue O), k]; simpa using lt)
  haveI := Fact.mk hp
  have := (k ((⟨a, ha⟩ : O) ^ p ^ e - (⟨b, hb⟩ : O) ^ p ^ e)).2 h
  rw [map_sub, map_pow, map_pow, ← sub_pow_char_pow, ← map_sub] at this
  exact (k ((⟨a, ha⟩ : O) - ⟨b, hb⟩)).1 (pow_eq_zero_iff (pow_ne_zero e hp.ne_zero) |>.1 this)
theorem w667225 (W : w654877 m V τ w) {f : T.R} (h : w387077 V (τ f)) (u : V.valuation (constantCoeff (τ f)) = 1) : w.valuation (T.ι f) = 1 :=
  (w626910 w (W.2 f h).1).2 fun l => u.not_lt ((W.2 f h).2.1 l 0)
theorem w472768 (W : w654877 m V τ w) {f : T.R} (h : w943200 V (τ f)) : w.valuation (T.ι f) < 1 := (W.2 f (w974869 h)).2.2 h
theorem v648556 {L : Type} [Field L] (O : ValuationSubring L) (a : T.R →+ L) (h : ∀ j, ∀ f ∈ m.B V A, T.v593690 j f → O.valuation (a f) < 1) :
    ∀ f ∈ m.B V A, O.valuation (a f) < 1 := fun f r => by
  rw [w415757 f, map_sum]; exact O.valuation.map_sum_lt one_ne_zero fun j _ => h j _ (w064678 r j) (w279595 f j)
theorem w422961 (cn : w911734) (inj : w256031) : w065527 := by
  intro T m V p G e s g Φ x I τ σ Ψ A B F S l w368920 cp γ hγ
  obtain ⟨w582664, cg⟩ := w811618 inj T m V p G e s g Φ x I τ σ Ψ A B F S l w368920
  obtain ⟨c, -⟩ := B.w219048
  obtain ⟨w, W⟩ := w430715 inj T m V p G x I τ c
  obtain ⟨hp, K, π, s', w309973, w113447⟩ := id G
  obtain ⟨A', le, l'⟩ := m.w502688 ((T.up A l.1).2.1 _ (w170906 l.1 g))
  obtain ⟨ι, _, a, a1, ⟨i₀, a2⟩, a3⟩ := v588094 (m := m) l.2.1 l'.op
  have cm : ∀ d f, (w.comap (T.ext (T.ρ d).toRingEquiv).toRingHom).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (T.ρ d f)) < 1 := fun d f =>
    (w308652 _ _ _).trans (by rw [show (T.ext (T.ρ d).toRingEquiv).toRingHom (T.ι f) = T.ι (T.ρ d f) from w584038 _ _])
  obtain ⟨Q, _, hQ⟩ := W.1.w481399 A'
  choose R w588463 w678882 using fun i => (W.1.v663963 (mul_mem hγ (l.2.1 (a1 i)))).w481399 A'
  obtain ⟨i, -, hi⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := R) i₀ i₀ (fun i _ _ _ => w588463 i) (I := Q)).1 fun b hb => by
    have n := (hQ (∏ i, ⟨_, l'.w006465 V (l.2.1 (a1 i)) b.2⟩)).1 (Q.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
      ((congrArg (· ∈ Q) (Subtype.ext ((m.w708764.1 b.2).1 _ a2) : ⟨_, l'.w006465 V (l.2.1 (a1 i₀)) b.2⟩ = b)).mpr hb))
    rw [SubmonoidClass.coe_finset_prod] at n
    have := (cm _ _).1 (cn T m V K π s' p hp w309973 w113447 cp A l.1 l.2.1 w368920 w _ W.1 (W.1.v663963 hγ) _ (m.w708764.2 ⟨(a3 _ (m.w708764.1 b.2).1).2.2,
      (m.w708764.1 (prod_mem fun i _ => l'.w006465 V (l.2.1 (a1 i)) b.2)).2⟩) n)
    by_contra z
    refine this.ne ?_
    rw [map_prod, map_prod, map_prod]
    exact Finset.prod_eq_one fun i t => (w626910 w (W.1.int (m.w708764.1 (l'.w006465 V hγ (l'.w006465 V (l.2.1 (a1 i)) b.2))).2)).2 fun v =>
      z (Set.mem_biUnion t ((w678882 i b).2 ((cm _ _).2 (w735624 γ (a i) b.1 ▸ v))))
  have d0 := mul_mem hγ (l.2.1 (a1 i))
  have st : ∀ n : ℕ, ∀ b ∈ m.B V A', w.valuation (T.ι b) < 1 → w.valuation (T.ι (T.ρ ((γ * a i) ^ n) b)) < 1 := fun n b r v => by
    induction n with
    | zero => simpa using v
    | succ n k => rw [pow_succ', w735624]; exact (cm _ _).1 ((w678882 i _).1 (hi ((hQ ⟨_, l'.w006465 V (pow_mem d0 n) r⟩).2 k)))
  have d1 := Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd (m.op.2 _ (w170906 m.op.1 g)) d0 (n := (w899098 m m g).factorial)
    fun _ => Nat.dvd_factorial
  have d2 : ((γ * a i) ^ (w899098 m m g).factorial)⁻¹ * γ ^ (w899098 m m g).factorial ∈ A := by
    haveI := l.2.2
    refine (QuotientGroup.eq (s := A.subgroupOf m.Γ) (a := (⟨_, d0⟩ : m.Γ) ^ (w899098 m m g).factorial) (b := (⟨γ, hγ⟩ : m.Γ) ^ (w899098 m m g).factorial)).1 ?_
    rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.eq.2 (show (⟨_, d0⟩ : m.Γ)⁻¹ * ⟨γ, hγ⟩ ∈ A.subgroupOf m.Γ by
      simpa [Subgroup.mem_subgroupOf] using a1 i)]
  have sf : ∀ f ∈ T.v062926 A', w.valuation (T.ι f) < 1 → w.valuation (T.ι (T.ρ ((γ * a i) ^ (w899098 m m g).factorial) f)) < 1 := fun f r v => by
    obtain ⟨t, t1, u, u1, t2, w823203⟩ := w113447.v807956 l'.le W.1 r (w409063 _).one_mem one_ne_zero (by simpa using (w.valuation_le_one_iff _).1 v.le)
    obtain ⟨M, M0, -, hM⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (m.op.2 _ l'.op) d1.2
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero M0.ne'
    rw [mul_one] at w823203
    have := st (w899098 m m g).factorial u u1 (by rwa [← w823203, map_mul, map_mul, t2, one_mul])
    rwa [← w823203, map_mul, map_mul, map_mul, (w626910 w (W.1.int (m.w708764.1 (l'.w006465 V d1.2 t1)).2)).2 fun z => t2.not_lt (by
      have := st ((w899098 m m g).factorial * M) _ (l'.w006465 V d1.2 t1) z
      rwa [← w735624, pow_mul, ← pow_succ, (m.w708764.1 t1).1 _ hM.1] at this), one_mul] at this
  refine ⟨_, ⟨d1.2, d1.1⟩, d2, ?_⟩
  generalize (γ * a i) ^ (w899098 m m g).factorial = d at d1 sf
  obtain ⟨γ', r, k⟩ := (w966180 T m A l.1).1 T.R ((T.ρ (g * d * g⁻¹) : T.R →+* T.R).comp Ψ.toRingHom) Ψ.toRingHom _ le_rfl fun f t =>
    m.w887954 (V := ⊤) (K := ⊤) (m.w349825 (S := (m.A ⊤ ⊤).comap Ψ.toRingHom) (fun c _ => let ⟨_, _, e⟩ := w163770 S.1.1 c
      e.symm.subst (motive := (· ∈ m.A ⊤ ⊤)) (m.w320738 trivial)) (fun j => (S.2.1 j).symm.subst (motive := (· ∈ m.A ⊤ ⊤)) (m.w643224 ⊤ j))
      (m.w903388 t)) _ d1.1
  replace k : ∀ f ∈ T.v062926 A, T.ρ (g * d * g⁻¹) (Ψ f) = Ψ (T.ρ γ' f) := k
  have w383109 : ∀ {d}, d ∈ m.Γ → ∀ f ∈ m.B V A, T.ι (T.ρ d f) ∈ w := fun r f t => W.1.int (m.w708764.1 ((v836415 l).w006465 V r t)).2
  let φ (d : T.G) (r : d ∈ m.Γ) := (T.ι.comp ((T.ρ d : T.R →+* T.R).comp (m.B V A).subtype)).codRestrict w fun f => w383109 r f.1 f.2
  have := (w663136 inj T m V p G A l.1 l.2.1 w368920).2 w _ (φ d d1.2) (φ γ' r) (IsLocalRing.maximalIdeal.isMaximal w).ne_top
    (fun f t => Subtype.ext (congrArg T.ι ((m.w887954 t _ d1.2).trans (m.w887954 t _ r).symm)))
    (c.1.2.imp fun n v => ⟨v.1, fun f t => (w.valuation_eq_one_iff _).2 (by
      change w.valuation (T.ι (T.ρ d f.1)) = 1
      rw [t, m.w887954 (m.w583846 V (K := ⊤) n) _ d1.2]
      exact w667225 W (w263753 inj G c (m.w583846 V n)) (by rw [c.2.2.1, v.2]))⟩) fun f => (w.valuation_lt_one_iff _).2
    (v648556 w ((T.ι.comp (T.ρ d : T.R →+* T.R)).toAddMonoidHom - (T.ι.comp (T.ρ γ' : T.R →+* T.R)).toAddMonoidHom) (fun j f t h => by
      have f1 := (m.w708764.1 t).1
      have w733844 := m.w053239 (I 0)
      have u := w.valuation.map_sub_lt (w472768 W ((cg j _ ((v836415 l).w006465 V r t) (w230087 h)).2 (I 0))) (sf _ (w154429 le ((w409063 _).sub_mem
        ((w409063 _).mul_mem ((w409063 _).pow_mem (w154429 (inf_le_left.trans l.2.1) w733844) _) (w154429 inf_le_right
          (w995280 B.pb.1 ((S.2.2.1 f).2 f1)))) ((w409063 _).mul_mem ((w409063 _).pow_mem (w154429 inf_le_right (w995280 B.pb.1 (w154429 l.2.1 w733844))) _)
          ((w409063 _).pow_mem (w154429 inf_le_left f1) _)))) (w472768 W ((cg j f t h).2 (I 0))))
      simp only [map_sub, map_mul, map_pow, (w425797 B.pb.1 d _).trans (congrArg Φ (k f f1)), w995280 B.pb.1 w733844 d d1.1, w733844 _ d1.2] at u
      rw [sub_sub_sub_cancel_left, ← mul_sub, map_mul, map_pow, w667225 W (B.fr _).1 (by rw [c.2.2.1, w727702 B, (w680404 G c).2]), one_pow,
        one_mul] at u
      exact w307423 w hp (by simpa using (W.1.w246155 p).2 (by simpa using w113447.w420516.1)) (w383109 d1.2 f t) (w383109 r f t) u) f.1 f.2)
  intro f t
  obtain ⟨n, v⟩ := w113447.w356739 hp t
  have := w644635 (congrArg Subtype.val (RingHom.congr_fun this ⟨_, v⟩))
  rw [k f t, show T.ρ d f = T.ρ γ' f by simpa [hp.ne_zero] using this]
theorem w741062 (h : m.w300491 V y) : ∃ i, V.valuation (T.ev y (m.z i)) = 1 := by
  obtain ⟨c, k, u⟩ := h.2
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.w872670.1.ne (by simpa using m.w872670.2 _ k))
  obtain ⟨a, e⟩ := (dvd_pow_self (w470140 m V i) (Finsupp.mem_support_iff.1 r)).trans (Finset.dvd_prod_of_mem (fun i => w470140 m V i ^ c i) r)
  have e' : m.v454453 c = m.z i * a.1 := by simpa [w470140, v454453, Finsupp.prod] using congrArg Subtype.val e
  rw [e', map_mul, map_mul] at u
  exact ⟨i, eq_one_of_one_le_mul_left ((V.valuation_le_one_iff _).2 (h.1 i)) ((V.valuation_le_one_iff _).2 (m.w321603 h.1 _ a.2)) u.ge⟩
theorem w614051 (h : m.w300491 V y) {t : ℂˣ} (u : V.valuation t.1 = 1) : m.w300491 V (t • y) :=
  ⟨fun i => (m.w617143 i t y).symm.subst (motive := (· ∈ V)) (mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u.le) 1) (h.1 i)),
    h.2.imp fun c k => ⟨k.1, (congrArg _ (m.w037928 c t y)).trans (by rw [map_mul, map_pow, u, one_pow, one_mul, k.2])⟩⟩
theorem w124499 (inj : w256031) : w778952 := by
  rintro T m V p G e s g Φ x I τ σ Ψ A B F S l w368920 w A' y y' W le on pt ⟨ε, e1, e2, w694113⟩ mv fr
  obtain ⟨w582664, cg⟩ := w811618 inj T m V p G e s g Φ x I τ σ Ψ A B F S l w368920
  have w053395 := le.trans inf_le_left
  have w332852 := fun i => m.w152723 l.2.1 (m.w643224 V i)
  obtain ⟨θ, t1⟩ := w479638 (Φ : T.R →ₐ[w340002] T.R) ε
  replace t1 : ∀ j f, T.v593690 j f → θ f = Φ f * ε ^ j := t1
  obtain ⟨i, u⟩ := w741062 on.1
  have key : ∀ j, ∀ f ∈ m.B V A, T.v593690 j f → V.valuation (T.ev y (m.z i) ^ (p ^ e * j) * T.ev (s • g • y) (Ψ f) -
      T.ev (s • g • y) (m.z i) ^ j * T.ev y f ^ p ^ e) < 1 := fun j f t h => by
    have b : Φ (Ψ f) * ε ^ j ∈ m.B V A' := m.w708764.2 ⟨(w409063 _).mul_mem (w154429 (le.trans inf_le_right) (w995280 B.pb.1
      (m.w708764.1 ((w582664 f).2 t)).1)) ((w409063 _).pow_mem (m.w708764.1 e1).1 j), t1 j _ (S.1.2.1 j f h) ▸ m.w353934 (θ : T.R →+* T.R)
      (fun a r => (m.w708764.1 (m.w349825 (S := (m.B V A').comap (θ : T.R →+* T.R)) (fun c v => (θ.commutes c).symm.subst
        (motive := (· ∈ m.B V A')) (m.w152723 (w053395.trans l.2.1) (m.w320738 v))) (fun k => ((t1 1 _ (m.w617143 k)).trans (by ring)).symm.subst
        (motive := (· ∈ m.B V A')) (w694113 k)) r)).2) (m.w708764.1 ((w582664 f).2 t)).2⟩
    have := on.2 (ε ^ j * (m.z i ^ (p ^ e * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ p ^ e)) (by
      convert sub_mem (mul_mem (pow_mem (w046100 w053395 (w332852 i)) (p ^ e * j)) b) (mul_mem (pow_mem (w694113 i) j) (pow_mem (w046100 w053395 t) (p ^ e))) using 1
      ring) (by
      rw [map_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((w.valuation_le_one_iff _).2 (W.1.int (m.w708764.1 (pow_mem e1 j)).2)))
        (w472768 W ((cg j f t h).2 i)))
    rwa [map_mul, map_mul, map_pow, map_pow, e2, one_pow, one_mul, map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, B.pb.1,
      B.pb.1] at this
  have u' : V.valuation (T.ev (s • g • y) (m.z i)) = 1 := by
    obtain ⟨k, v⟩ := w741062 pt
    have := key 1 _ (w332852 k) (m.w617143 k)
    rw [Valuation.map_sub_swap, S.2.1, pow_one] at this
    exact eq_one_of_one_le_mul_left ((V.valuation_le_one_iff _).2 (pt.1 i)) ((V.valuation_le_one_iff _).2 (pow_mem (on.1.1 k) (p ^ e)))
      (by rw [← map_mul, v759357 this (by rw [map_mul, map_pow, u, v, one_pow, one_mul])])
  have n0 : T.ev (s • g • y) (m.z i) ≠ 0 := fun z => by simp [z] at u'
  have w514042 : V.valuation (T.ev y (m.z i) ^ p ^ e / T.ev (s • g • y) (m.z i)) = 1 := by rw [map_div₀, map_pow, u, u', one_pow, div_one]
  let t := Units.mk0 _ fun z => zero_ne_one ((map_zero V.valuation).symm.trans (z ▸ w514042))
  have w189535 := w614051 pt (t := t) w514042
  have c : ∀ f ∈ m.B V A, V.valuation (T.ev (t • s • g • y) f - T.ev y' f) < 1 := fun f r => by
    obtain ⟨f, rfl⟩ := Ψ.surjective f
    refine v648556 V (((T.ev (t • s • g • y) : T.R →+* ℂ).comp Ψ.toRingHom).toAddMonoidHom -
      ((T.ev y' : T.R →+* ℂ).comp Ψ.toRingHom).toAddMonoidHom) (fun j f r h => ?_) f ((w582664 f).1 r)
    change V.valuation (T.ev (t • s • g • y) (Ψ f) - T.ev y' (Ψ f)) < 1
    rw [mv f (m.w708764.1 r).1, ← sub_sub_sub_cancel_right _ _ (T.ev y f ^ p ^ e)]
    refine V.valuation.map_sub_lt (lt_of_eq_of_lt ?_ (key j f r h)) (fr f r)
    rw [← one_mul (V.valuation _), ← one_pow j, ← u', ← map_pow, ← map_mul, show T.ev (t • s • g • y) (Ψ f) = _ from S.1.2.1 j f h t _,
      mul_sub, ← mul_assoc, ← mul_pow, show _ * t.1 = _ from mul_div_cancel₀ _ n0, pow_mul]
  have c' := fun f r => (Valuation.map_sub_swap _ _ _).trans_lt (c f r)
  exact ⟨t * s, mul_smul t s (g • y) ▸ ⟨w189535, ⟨fun k => w755315 (c' _ (w332852 k)) (w189535.1 k), w189535.2.imp fun d k =>
    ⟨k.1, v759357 (c' _ (m.w152723 l.2.1 (m.w583846 V d))) k.2⟩⟩, c⟩⟩

end w581521.w243304.P
