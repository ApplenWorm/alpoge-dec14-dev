import P.M57530

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w468464
open w581521.w933418 w128585 Subring
open w397618 (w534253 w057085 Is)
open w397618.w534253 (w644635 w584038 w001073 w735624 v074746 w288762 w524589 w230087 w185959 w279595 w929262 w858263 w766155 w652441 w409063)
open w704916 (Val)
open w701186 (w816164)
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {T : w534253} {o : w057085 T D} {m : T.w558391} {ε : m.κ ≃ Fin (C.r 3)} {W : w128585 D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : w295602 D.n ℝ}

theorem w719578 (o : w057085 T D) (x : T.X) : o.pr x ∈ D.X := o.im.1 ▸ ⟨x, rfl⟩
theorem w310799 (o : w057085 T D) (k : y ∈ D.X) : ∃ x, o.pr x = y := ⟨_, (o.sc y k).1⟩
theorem w782745 (o : w057085 T D) (c : ℂˣ) (x : T.X) : o.pr (c • x) = o.pr x := ((o.im.2 _ _).2 ⟨c, rfl⟩).symm
theorem w402437 {k : m.κ} (o : w057085 T D) (n : T.ev x (m.z k) ≠ 0) : ∃ x', o.pr x' = o.pr x ∧ T.ev x' (m.z k) = 1 :=
  ⟨(Units.mk0 _ n)⁻¹ • x, w782745 o _ _, by rw [w397618.w534253.w558391.w395293]; simp [n]⟩
variable (t : w445784 o m ε W ψ)
include t
theorem w454389 {c : ℂ} (d : T.v593690 j f) (d' : T.v593690 j f') (n : T.ev x f' ≠ 0) (u : T.φ (ψ a) * T.ι f' = T.ι f)
    (v : c * T.ev x f' = T.ev x f) : W.w820043 (o.pr x) a c := (t.ev _ _ _).2 ⟨j, f, w804012 _, f', w804012 _, d, d', n, u, v⟩
theorem w263977 : ∃ c : ℂ, ∀ y ∈ D.X, c ≠ 0 ∧ ∀ l, T.ev (o.sec y) (m.z (ε.symm l)) = c * C.θ 3 y l :=
  let ⟨c, h⟩ := t.is.2.1.2
  ⟨c, fun y k => ⟨let ⟨i, n⟩ := m.w096560 (o.sec y); left_ne_zero_of_mul (h y k i ▸ n), fun l => by rw [h y k, ε.apply_symm_apply]⟩⟩
theorem v957874 (x : T.X) : ∃ c : ℂ, c ≠ 0 ∧ ∀ l, T.ev x (m.z (ε.symm l)) = c * C.θ 3 (o.pr x) l := by
  obtain ⟨c, h⟩ := w263977 t
  obtain ⟨u, r⟩ := (o.im.2 _ _).1 (o.sc _ (w719578 o x)).1
  have h := h _ (w719578 o x)
  exact ⟨u * c, mul_ne_zero u.ne_zero h.1, fun l => by rw [mul_assoc, ← h.2, ← w397618.w534253.w558391.w395293, ← r]⟩
theorem w581240 : T.ev x (m.z (ε.symm i)) ≠ 0 ↔ C.θ 3 (o.pr x) i ≠ 0 := let ⟨_, n, h⟩ := v957874 t x; by simp [h, n]
theorem w259715 (h : w090496 ψ (m.z (ε.symm i)) e) (n : T.ev x (m.z (ε.symm i)) ≠ 0) (d : T.v593690 j f) :
    W.w820043 (o.pr x) (e f) (T.ev x f / T.ev x (m.z (ε.symm i)) ^ j) :=
  w454389 t d (w596766 (m.w617143 _) j) (by rw [map_pow]; exact pow_ne_zero _ n) ((congrArg _ (map_pow T.ι _ j)).trans ((h.iff d).2 rfl))
    (by rw [map_pow, div_mul_cancel₀ _ (pow_ne_zero _ n)])
theorem w284746 (h : w090496 ψ (m.z (ε.symm i)) e) (n : T.ev x (m.z (ε.symm i)) = 1) (f : T.R) : W.w820043 (o.pr x) (e f) (T.ev x f) := by
  obtain ⟨N, c, u, rfl⟩ := T.w779923 f
  rw [map_sum, map_sum]
  exact w799733 (w719578 o x) _ fun j _ => by simpa only [n, one_pow, div_one] using w259715 t h (n.trans_ne one_ne_zero) (u j)
theorem w597279 (n : W.ζ 1 i ≠ 0) (u : ∀ l, W.f i l ∈ W.L (o.pr x)) : T.ev x (m.z (ε.symm i)) ≠ 0 := by
  obtain ⟨k, r⟩ := m.w096560 x
  obtain ⟨j, p, -, q, -, -, -, q0, w, -⟩ := (t.ev x _ _).1 (w464624 (w719578 o x) ⟨_, u (ε k)⟩)
  rw [w511031 t, ε.symm_apply_apply, div_mul_eq_mul_div, div_eq_iff (w726514 ((w292884 t).1 n)), ← map_mul, ← map_mul] at w
  have := mul_ne_zero r q0
  rw [← map_mul, w644635 w, map_mul] at this
  exact right_ne_zero_of_mul this
theorem w932188 {c : ℂ} (u : W.w820043 (o.pr (g • x)) a c) : W.w820043 (o.pr x) (W.π (o.mat g) a) c := by
  obtain ⟨j, p, -, q, -, dp, dq, q0, w, r⟩ := (t.ev _ _ _).1 u
  exact w454389 t (w230087 dp) (w230087 dq) (by rwa [w001073, inv_inv]) (w222792 t w g) (by rwa [w001073, w001073, inv_inv])
theorem v914241 (g : T.G) (a : W.F) : W.π (o.mat g⁻¹) (W.π (o.mat g) a) = a := by
  obtain ⟨j, p, q, -, -, q0, w⟩ := w348245 (ψ a)
  have := w222792 t (w222792 t w g) g⁻¹
  rw [inv_inv, v074746, v074746, ← w] at this
  exact inj ψ (mul_right_cancel₀ (w726514 q0) this)
theorem w344779 {T₀ : Finset (Fin (C.r 3))} (k : T₀ ∈ C.𝒯 3) (i : Fin (C.r 3)) {S X : Type} [CommRing S] [CommRing X] (ι : S →+* T.R)
    (n : Function.Injective ι) (y : m.κ → S) (r : ∀ k, ι (y k) = m.z k) (p : S →+* X)
    (u : ∀ l, l = i ∨ l ∈ T₀ → IsUnit (p (y (ε.symm l)))) : ∃ c ∈ m.χ, ∀ k ∈ c.support, IsUnit (p (y k)) := by
  classical
  obtain ⟨a, E, h1, h2, h3⟩ := t.is.1.w644741
  have v : ∀ l, l = i ∨ l ∈ T₀ → IsUnit (p (y (E.symm fun _ => l))) := fun l q => by
    have : y (ε.symm l) * y (ε.symm l) ^ (a + 1) = y (E.symm fun _ => l) * ∏ j, y (ε.symm (E (ε.symm l) j)) := n (w652441 fun x => by
      obtain ⟨c, -, w⟩ := v957874 t x
      obtain ⟨b, w'⟩ := h1 x
      rw [w221738] at w'
      simp only [map_mul, map_pow, map_prod, r]
      rw [w' (E.symm _)]
      nth_rw 1 [w']
      simp only [w, E.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring)
    have q := (u l q).mul ((u l q).pow (a + 1))
    rw [← map_pow, ← map_mul, this, map_mul] at q
    exact isUnit_of_mul_isUnit_left q
  refine ⟨(T₀.val.map (E.symm fun _ => ·) + .replicate (m.e - T₀.card) (E.symm fun _ => i)).toFinsupp, (h3 _).2 ⟨?_, T₀, k, fun l q =>
    ⟨E.symm fun _ => l, by simp [q, funext_iff], 0, by simp⟩⟩, fun l q => ?_⟩
  · exact (Multiset.toFinsupp_sum_eq _).trans (by simp [h2 _ k])
  · rw [Multiset.toFinsupp_support, Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_map, Multiset.mem_replicate] at q
    obtain ⟨l, q, rfl⟩ | ⟨-, rfl⟩ := q
    exacts [v l (.inr q), v i (.inl rfl)]
theorem w265582 : W.w528174 o m ε.symm := fun x τ c => by
  let S := (nonZeroDivisors ℂ).comap (T.ev x)
  have hS : S ≤ nonZeroDivisors T.R := fun _ k => mem_nonZeroDivisors_of_ne_zero (w677782 (nonZeroDivisors.ne_zero k))
  have u : ∀ r : S, IsUnit (τ.toRingHom r) := fun r =>
    MvPowerSeries.isUnit_iff_constantCoeff.2 ((c r).symm ▸ (nonZeroDivisors.ne_zero r.2).isUnit)
  have v := fun a : W.L (o.pr x) => (t.ev x _ _).1 (w464624 (w719578 o x) a)
  let k := ((T.φ.comp ψ.toRingHom).comp (W.L (o.pr x)).subtype).codRestrict (Localization.subalgebra.ofField T.Ω S hS) fun a =>
    let ⟨_, p, _, q, _, _, _, q0, w, _⟩ := v a
    ⟨p, q, mem_nonZeroDivisors_of_ne_zero q0, (eq_mul_inv_iff_mul_eq₀ (w726514 (w677782 q0))).2 w⟩
  have key : ∀ (a : W.L (o.pr x)) p q, T.φ (ψ a) * T.ι q = T.ι p → IsLocalization.lift u (k a) * τ q = τ p := fun a p q w => by
    have := congrArg (IsLocalization.lift u) (Subtype.ext w : k a * algebraMap _ _ q = algebraMap _ _ p)
    rwa [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at this
  refine ⟨(IsLocalization.lift u).comp k, fun a => ?_, fun i n => ⟨(w581240 t).2 n, fun β l a r => key a _ _ ?_⟩⟩
  · obtain ⟨_, p, _, q, _, _, _, q0, w, r⟩ := v a
    have := congrArg MvPowerSeries.constantCoeff (key a p q w)
    rw [map_mul, c, c, ← r] at this
    exact mul_right_cancel₀ q0 this
  · rw [r, w617143 t, div_mul_cancel₀ _ (w726514 (w677782 ((w581240 t).2 n)))]
theorem den (E : Finset W.F) : ∃ y ∈ D.X, ∀ a ∈ E, ∃ z, W.w820043 y a z ∧ (z = 0 → a = 0) := by
  classical
  choose j p q dp dq q0 w using fun a => w348245 (ψ a)
  have p0 : ∀ a, p a = 0 → a = 0 := fun a u => by simpa [u, q0] using w a
  obtain ⟨x, n⟩ := not_forall.1 (mt w766155 (Finset.prod_ne_zero_iff.2 fun a (k : a ∈ E.erase 0) =>
    mul_ne_zero (mt (p0 a) (Finset.ne_of_mem_erase k)) (q0 a)))
  rw [map_prod] at n
  refine ⟨_, w719578 o x, fun a k => ?_⟩
  rcases eq_or_ne a 0 with rfl | u
  · exact ⟨0, w558381 (w719578 o x), fun _ => rfl⟩
  have := Finset.prod_ne_zero_iff.1 n a (Finset.mem_erase.2 ⟨u, k⟩)
  rw [map_mul, mul_ne_zero_iff] at this
  exact ⟨_, w454389 t (dp a) (dq a) this.2 (w a) (div_mul_cancel₀ _ this.2), fun r => (div_ne_zero this.1 this.2 r).elim⟩
theorem w225675 (i) : W.B ⊤ 3 i ≤ W.Z ⊤ i := fun a u => by
  by_cases n : W.ζ 1 i = 0
  · have v : IsIntegral w340002 a := isIntegral_trans (A := integralClosure w340002 W.F) a (w079515 (w319990 (S := (integralClosure w340002 W.F).toSubring)
      (w647731 fun c _ => isIntegral_algebraMap) fun l => by simp [w128585.f, n]) u.2)
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one w340002 a (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible v))
    exact le_sup_left (a := w220534 _ _) (w320738 trivial)
  obtain ⟨e, h⟩ := v874003 t n
  obtain ⟨j, f, p, -, rfl⟩ := w211739 (V := ⊤) t h w218894 t.is.1.w499190 u
  exact w156293 (V := ⊤) t h f (m.w903388 (m.w708764.1 p).1)
omit t
theorem v799560 : v191352 := fun D C s K T o m ε W ψ _ _ _ t => by
  refine ⟨fun y k => ?_, den t, fun d α h y k a z => ?_, fun d α h i l => ?_, fun d α d' β h h' => ?_, fun a => ?_, fun y k i => ?_,
    fun M i η v c n ⟨T₀, k, u⟩ => ?_, fun M i η y y' v n p p' => ?_, fun γ h y k u => ?_, w225675 t, w265582 t⟩
  · obtain ⟨x, rfl⟩ := w310799 o k
    refine ⟨fun c => w454389 t (w185959 c) w647321 (by simp) (by rw [t.cs, map_one, mul_one]) (by simp), fun a n => ?_⟩
    obtain ⟨j, p, -, q, -, dp, dq, q0, w, r⟩ := (t.ev x _ _).1 (w464624 k a)
    have p0 : T.ev x p ≠ 0 := r ▸ mul_ne_zero n q0
    exact (w454389 t dq dp p0 (by rw [map_inv₀, map_inv₀, ← w, inv_mul_cancel_left₀ (left_ne_zero_of_mul (w ▸ w726514 (w677782 p0)))])
      (div_mul_cancel₀ _ p0)).v509008
  · obtain ⟨x, rfl⟩ := w310799 o k
    obtain ⟨g, rfl⟩ := w352034 o h
    rw [← o.eqv]
    exact ⟨fun u => v914241 t g a ▸ w932188 t ((inv_smul_smul g x).symm ▸ u), w932188 t⟩
  · obtain ⟨g, rfl⟩ := w352034 o h
    have q : ∀ {e}, w090496 ψ (m.z (ε.symm i)) e → e (T.ρ g⁻¹ (m.z (ε.symm l))) = W.ζ (o.mat g) l / W.ζ 1 i := fun h =>
      inj ψ (by rw [h.2 1 _ (w230087 (m.w617143 _)), w617143 t, pow_one])
    refine ⟨?_, fun y k => ?_⟩
    · by_cases n : W.ζ 1 i = 0
      · rw [n, div_zero]; exact zero_mem _
      obtain ⟨e, h⟩ := v874003 t n
      exact q h ▸ w660679 (V := ⊤) t h (m.w159352 _)
    obtain ⟨c, r⟩ := w263977 t
    obtain ⟨u, v, w⟩ := (o.sc y k).2 g
    refine ⟨fun n => u.ne_zero (by rw [w, n, zero_pow T.kpos.ne']), fun n => ?_⟩
    have n' := ((r y k).2 i).trans_ne (mul_ne_zero (r y k).1 n)
    obtain ⟨e, h'⟩ := v874003 t ((w292884 t).2 (w677782 n'))
    have a := w259715 t h' n' (w230087 (g := g⁻¹) (m.w617143 (ε.symm l)))
    have b := w259715 t h' n' (m.w617143 (ε.symm l))
    have r' := (r _ (w711136 h k)).2 l
    rw [v, w397618.w534253.w558391.w395293, mul_comm, ← eq_div_iff u.ne_zero] at r'
    rw [q h', w001073, inv_inv, r', div_div] at a
    rw [w403571 t h', (r y k).2 l] at b
    rw [(o.sc y k).1, (r y k).2 i, pow_one] at a b
    rw [mul_left_comm] at a
    rw [mul_div_mul_left _ _ (r y k).1] at a b
    exact ⟨by rwa [t.is.2.2, ← w], b⟩
  · obtain ⟨g, rfl⟩ := w352034 o h
    obtain ⟨g', rfl⟩ := w352034 o h'
    refine ⟨fun i l => inj ψ ?_, fun γ k => funext fun l => inj ψ (mul_right_cancel₀ (w726514 T.w450665.1) ?_)⟩
    · rw [← map_mul, w476996 t, t.pi, w617143 t, map_div₀, w584038, w584038, mul_inv_rev, w735624]; rfl
    · obtain ⟨c, u, w⟩ := w805267 t.is.1.w499190 k
      rw [← w, ← map_mul, t.w959335, t.w959335, mul_inv_rev, w735624, m.w053239 _ _ (inv_mem u)]
  · obtain ⟨j, p, q, -, -, q0, w⟩ := w348245 (ψ a)
    obtain ⟨A, v, r⟩ := m.w668241 ![p, q]
    obtain ⟨M, n, u⟩ := (o.op A).1 v.op
    refine ⟨3 * M, ⟨by positivity, dvd_mul_right _ _⟩, w086218 (dvd_mul_left _ _) (w002804.2 fun γ k => ?_)⟩
    obtain ⟨g, c⟩ := w352034 o (w316940 k)
    have := w222792 t w g
    rw [show T.ρ g⁻¹ p = p from r 0 _ (inv_mem (u g γ k c)), show T.ρ g⁻¹ q = q from r 1 _ (inv_mem (u g γ k c)), ← w, c] at this
    exact inj ψ (mul_right_cancel₀ (w726514 q0) this)
  · obtain ⟨x, rfl⟩ := w310799 o k
    rw [← w581240 t]
    refine ⟨fun n => ⟨(w292884 t).2 (w677782 n), fun a u => ?_⟩, fun n => w597279 t n.1 fun l => n.2 (w708049 (w706542 l))⟩
    obtain ⟨e, h⟩ := v874003 t ((w292884 t).2 (w677782 n))
    obtain ⟨j, f, -, q, rfl⟩ := w859104 (V := ⊤) t h u
    exact (w259715 t h n q).v509008
  · obtain ⟨e, h⟩ := v874003 t n
    obtain ⟨A, L⟩ := w807546 o M
    have l := w799668 t.is.1 v L
    let p : w409063 A →+* ℂ := η.comp (e.restrict _ _ fun f r => w415639 (V := ⊤) t h v L f (w397618.w534253.w558391.w480886 r))
    let y : m.κ → w409063 A := fun k => ⟨_, fun g r => m.w053239 k g (l.le r)⟩
    have p1 : p (y (ε.symm i)) = 1 := (congrArg η (Subtype.ext (h.v122109 (m.w617143 _)))).trans η.map_one
    obtain ⟨x, r⟩ := m.w809121 (w409063 A).val ⟨p, fun b => c _ b (w250315 t h b)⟩ l.op (·.2) (fun b w => (congrArg p (Subtype.ext w)).trans p.map_zero)
      y (fun _ => rfl) ((w344779 t k i (w409063 A).val.toRingHom Subtype.val_injective y (fun _ => rfl) p fun l q => q.elim
        (fun q => q ▸ p1 ▸ isUnit_one) fun q => (u l q _ (w403571 t h l)).isUnit).imp fun _ => And.imp_right fun w k q => (w k q).ne_zero)
    refine ⟨o.pr x, fun ⟨a, w⟩ => ?_⟩
    obtain ⟨j, f, q, -, rfl⟩ := w211739 (V := ⊤) t h v L w
    exact (r ⟨f, (m.w708764.1 q).1⟩ : η _ = T.ev x f).symm ▸ w284746 t h ((r (y _)).symm.trans p1) f
  · obtain ⟨e, h⟩ := v874003 t n
    obtain ⟨A, L⟩ := w807546 o M
    have l := w799668 t.is.1 v L
    have b := w415639 (V := ⊤) t h v L
    have q : ∀ {y}, W.w300491 y η → ∃ x, o.pr x = y ∧ ∀ f r, T.ev x f = η ⟨_, b f r⟩ := fun p => by
      obtain ⟨x, rfl⟩ := w310799 o p.v509008
      obtain ⟨x', r, w⟩ := w402437 o (w597279 t n fun k => p.le (w403571 t h k ▸ b _ (m.w152723 l.le (m.w643224 _ _))))
      exact ⟨x', r, fun f u => (r ▸ w284746 t h w f).v584265 (p ⟨_, b f u⟩)⟩
    obtain ⟨x, rfl, r⟩ := q p
    obtain ⟨x', rfl, r'⟩ := q p'
    obtain ⟨g, u, rfl⟩ := m.sep A l.op l.le x x' fun f k => (r' f (w397618.w534253.w558391.w480886 k)).trans (r f (w397618.w534253.w558391.w480886 k)).symm
    obtain ⟨γ, w, c⟩ := (w530776 L).1 u
    exact ⟨γ, w, by rw [o.eqv, c, w149260]⟩
  · obtain ⟨x, rfl⟩ := w310799 o k
    obtain ⟨g, r, w⟩ := w805267 t.is.1.w499190 h
    obtain ⟨c, q⟩ := (o.im.2 x (g • x)).1 (by rw [o.eqv, w, w149260, u])
    rw [m.free g r x c q, map_one, ← w086039] at w
    exact Units.ext (w096662 w).symm

end w581521.w167885.w468464
