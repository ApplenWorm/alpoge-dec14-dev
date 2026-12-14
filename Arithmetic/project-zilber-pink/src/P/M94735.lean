import P.M12150

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.v169275.P
open MvPowerSeries w581521.w397618
open w581521.w397618.w534253 hiding X ext

theorem v959090 {Ω σ : Type} [Field Ω] [CharZero Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N : ℕ} {π : Ω} (d : w943908 K L N)
    (h : w322545 K w π) {Θ : Ω →+* MvPowerSeries σ Ω} (c0 : ∀ y, constantCoeff (Θ y) = y) (cs : Θ π = C π)
    (k : ∀ μ, ∀ a ∈ K, a ∈ w → coeff μ (Θ a) ∈ w) (e : ∀ y ∈ L, y ∈ w → ∃ a ∈ K, w.valuation (y - a) ≤ w.valuation π)
    (μ : σ →₀ ℕ) : ∀ y ∈ L, y ∈ w → coeff μ (Θ y) ∈ w := by
  induction μ using WellFoundedLT.induction with
  | ind μ ih =>
    obtain rfl | w310890 := eq_or_ne μ 0
    · exact fun y _ b => by rwa [coeff_zero_eq_constantCoeff_apply, c0]
    obtain ⟨n, hn⟩ := v832321 Ω K L w π N d h (.mk' (fun y => coeff μ (Θ y)) fun x y => by simp only [map_add])
      (fun a x b y z u => w360058 c0 w.toSubring w310890 (fun ν l => ih ν l a x z) fun ν l => ih ν l b y u) (k μ)
    induction n with
    | zero => simpa using hn
    | succ n ih' =>
      refine ih' fun y a b => ?_
      obtain ⟨c, c1, c2⟩ := e y a b
      have := add_mem (mul_mem (pow_mem (w424625 h.2.2.1) n) (k μ c c1 (sub_sub_cancel y c ▸ sub_mem b (w424625 (c2.trans_lt h.2.2.1)))))
        (hn _ (div_mem (sub_mem a (d.1 c1)) (d.1 h.1)) (w269440 c2))
      rwa [pow_succ, mul_assoc, ← mul_add, AddMonoidHom.mk'_apply, ← coeff_C_mul, ← cs, ← map_mul, mul_div_cancel₀ _ h.2.1,
        ← map_add, ← map_add, add_sub_cancel] at this

variable {T : w534253} {m m' : T.w558391} {V : ValuationSubring ℂ} {p : ℕ} {w : ValuationSubring T.Ω} {Φ : T.R ≃ₐ[w340002] T.R}
theorem w127396 (h : ∀ i, IsIntegral (m'.A V ⊤) (Φ (m.z i))) {f : T.R} (a : f ∈ m.A V ⊤) : IsIntegral (m'.A V ⊤) (Φ f) :=
  m.w349825 (S := (integralClosure (m'.A V ⊤) T.R).toSubring.comap (Φ : T.R →+* T.R)) (fun c k => show IsIntegral _ (Φ _) by
    rw [Φ.commutes]; exact isIntegral_algebraMap (x := (⟨_, m'.w320738 k⟩ : m'.A V ⊤))) h a

theorem v675756 (w733006 : w211167) (le : w681056) : w672629 := by
  intro T m m' V p s g Φ ⟨⟨_, G, G', _⟩, ⟨b, _⟩, _⟩ int f hf H x I τ ⟨h, ⟨c, hc, u⟩, t⟩ h' μ
  obtain ⟨Θ, θ⟩ := w456816 T m V p G c hc I (w713276 u).2
  obtain ⟨N, g₀, e, -⟩ := θ.reg f μ
  obtain ⟨j, hj⟩ := ((w733006 T m' V p G').2.1 (Φ.symm g₀)).1
  obtain ⟨M, hM⟩ := ((w733006 T m' V p G').2.1 _).2.2 (w127396 int (w705612 G c I))
  have := m'.w082776 (T.ev (s • g • x) : T.R →+* ℂ) V (m'.w321603 h'.1) (((w733006 T m' V p G').2.1
    (Φ.symm (v674267 m c I ^ (M * j) * g₀))).2.1 fun w' u' => by
      by_cases q : w'.valuation (T.ι (Φ.symm (m.z (I 0)))) < 1
      · have := mul_mem (pow_mem (w269440 ((map_pow _ _ M).trans_le (hM w' u' (by
          rw [v674267, mul_left_comm, map_mul, map_mul]
          exact small q (u'.int (w127396 int (mul_mem (m.w583846 V c) (v904923 G I)))))))) j) (u'.int hj)
        simp only [map_mul, map_pow, map_natCast, div_pow, ← mul_assoc, pow_mul] at this ⊢
        rwa [div_mul_cancel₀ _ (pow_ne_zero j (Nat.cast_ne_zero.2 G.1.ne_zero))] at this
      obtain ⟨v, w665339, w553964⟩ := H (w601501 Φ.symm w') ((w379065 (Φ := Φ.symm) (w := w')).symm ▸ u')
        ⟨_, (w389279 (w613064.2 (u'.int (int _)))).eq_of_not_lt (mt w512988.1 q)⟩
      rw [← w613064, map_mul, ← e]
      generalize w601501 Φ.symm w' = w at v w665339 w553964
      have hw := fun n => (v ⟨_, pow_mem (w705612 G c I) n⟩).1
      obtain ⟨K, π, ⟨⟨d, q⟩, w553964⟩, w413455⟩ := le.1 T V p _ G.1 (w991681 G) (w150951 (le.2 T m V p G _ (w737418 (m' := m') g) (w476996 m' Φ) (by
        rintro _ ⟨i, rfl⟩ γ q; exact w995280 b q (m'.w053239 i)) (Set.finite_range _)) w553964) 1 _ _ fun _ => hf
      refine mul_mem (hw _) (mul_mem (hw _) (v959090 d (q w v).1 θ.c0 (θ.cs π) (fun ν y w223984 y2 => ?_) w553964 μ _ (w413455 0) w665339))
      have w015032 : ∀ ν (a : m.A V ⊤), coeff ν (Θ (T.ι a.1)) ∈ w := fun ν a => by
        obtain ⟨N, g, e, q⟩ := θ.reg a ν
        exact v058612 (a := T.ι (v674267 m c I ^ N)) (by
          rw [map_pow, map_pow, v.v791575 (a := ⟨_, w705612 G c I⟩) fun n => (w707656 h.1 n).ne u, one_pow]) (e ▸ (v ⟨g, q a.2⟩).1)
      obtain ⟨a, a', w747348, w583709⟩ := (q w v).2 y w223984 y2
      induction ν using WellFoundedLT.induction with
      | ind ν ih =>
        obtain rfl | w095620 := eq_or_ne ν 0
        · rwa [coeff_zero_eq_constantCoeff_apply, θ.c0]
        have := w360058 θ.c0 w.toSubring w095620 ih fun ν _ => w015032 ν a'
        rw [w583709] at this
        exact v058612 (v.v791575 w747348) (sub_sub_cancel _ (T.ι a'.1 * _) ▸ sub_mem (sub_mem (w015032 ν a) (mul_mem y2 (w015032 ν a'))) this))
  rw [RingHom.coe_coe, ← b, Φ.apply_symm_apply, map_mul, ← w205255 G hc (w713276 u).1 θ t _ _ _ _ e, ← mul_assoc] at this
  exact v058612 (by simp [u]) this

end w581521.v169275.P
namespace w581521.v169275.P
open Polynomial w581521.w397618
open w581521.w397618.w534253 hiding X ext
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {p : ℕ} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {a : m.A V ⊤} {j l : ℕ} {y y' : κ}
theorem w343049 (r : m.A V ⊤ →+* κ) : ∃ γ : m.A V ⊤ →+* κ[X], ∀ a n, (γ a).coeff n = r ⟨_, m.w022803 a.2 n⟩ := by
  have i := map_injective (m.A V ⊤).subtype Subtype.val_injective
  choose P e using fun a : m.A V ⊤ => (lifts_iff_coeff_lifts (f := (m.A V ⊤).subtype) (T.w868153 a.1)).2 fun n => ⟨⟨_, m.w022803 a.2 n⟩, rfl⟩
  replace e : ∀ a, (P a).map (m.A V ⊤).subtype = T.w868153 a.1 := e
  exact ⟨(mapRingHom r).comp ⟨⟨⟨P, i (by simp [e])⟩, fun a b => i (by simp [e])⟩, i (by simp [e]), fun a b => i (by simp [e])⟩,
    fun a n => (coeff_map _ n).trans (congrArg r (Subtype.ext ((coeff_map _ n).symm.trans (congrArg (·.coeff n) (e a)))))⟩
def v536558 (r : m.A V ⊤ →+* κ) : m.A V ⊤ →+* κ[X] := (w343049 r).choose
theorem w476766 (a : m.A V ⊤) (n : ℕ) : (v536558 r a).coeff n = r ⟨_, m.w022803 a.2 n⟩ := (w343049 r).choose_spec a n
theorem w167463 (h : T.v593690 j a.1) : v536558 r a = monomial j (r a) := Polynomial.ext fun n => by
  rw [w476766, coeff_monomial, ← map_zero r, ← apply_ite r]
  exact congrArg r (Subtype.ext (by rw [apply_ite Subtype.val]; exact (congrArg (·.coeff n) (w929262 h)).trans coeff_monomial))
theorem w122633 {S : Type} [Ring S] {f g : m.A V ⊤ →+* S} (c : ∀ a, a.1 ∈ T.w220534 V ⊤ → f a = g a) (z : ∀ i, f (w470140 m V i) = g (w470140 m V i))
    (a : m.A V ⊤) : f a = g a := by
  obtain ⟨b, h, e⟩ := m.w349825 (S := (f.eqLocus g).map (m.A V ⊤).subtype) (fun b k => ⟨⟨_, m.w320738 k⟩, c _ ⟨b, ⟨k, trivial⟩, rfl⟩, rfl⟩)
    (fun i => ⟨_, z i, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ h
theorem w537502 (h : a.1 ∈ T.w220534 V ⊤) : T.v593690 0 a.1 := h.elim fun c e => e.2 ▸ w185959 c
theorem w963110 (a : m.A V ⊤) : (v536558 r a).eval 1 = r a := w122633 (f := (evalRingHom 1).comp (v536558 r))
  (fun a h => by simp [w167463 (w537502 h)]) (fun i => by simp [w167463 (a := w470140 m V i) (m.w617143 i)]) a
variable (R : w583508 r)
include R
theorem w040173 {a b : m.A V ⊤} (h : r a = r b) : v536558 r a = v536558 r b := by
  have : m.v657442 V ⊤ ≤ RingHom.ker (v536558 r) := Ideal.span_le.2 fun a ⟨c, l, e⟩ => show v536558 r a = 0 by
    rw [w167463 (e ▸ w185959 c), (R.1 a).2 (w558391.w891931 l a e), map_zero]
  exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans (this ((R.1 _).1 (by rw [map_sub, h, sub_self]))))
theorem w770587 : w861256 r j y ↔ ∀ a a', y * r a' = r a → v536558 r a = monomial j y * v536558 r a' := by
  refine ⟨fun ⟨d, b, b', h1, h2, h3, h4⟩ a a' e => mul_left_cancel₀ (a := monomial d (r b')) (by simpa) ?_, fun h => ?_⟩
  · rw [← mul_assoc, monomial_mul_monomial, mul_comm _ y, h4, ← w167463 h1, ← w167463 h2, ← map_mul, ← map_mul]
    exact w040173 R (by rw [map_mul, map_mul, ← e, ← h4]; ring)
  · obtain ⟨a, a', z, e⟩ := w348245 R y
    obtain ⟨d, k⟩ := not_forall.1 (mt Polynomial.ext (show v536558 r a' ≠ 0 from fun q => z (by rw [← w963110, q, eval_zero])))
    exact ⟨d, ⟨_, m.w022803 a.2 (d + j)⟩, ⟨_, m.w022803 a'.2 d⟩, w279595 _ _, w279595 _ _, w476766 (r := r) a' d ▸ k, by
      rw [← w476766, ← w476766, h a a' e, coeff_monomial_mul]⟩
theorem w981540 {a a'} (z : r a' ≠ 0) (e : y * r a' = r a) (h : v536558 r a = monomial j y * v536558 r a') : w861256 r j y :=
  (w770587 R).2 fun b b' e' => mul_left_cancel₀ (show v536558 r a' ≠ 0 from fun q => z (by rw [← w963110, q, eval_zero])) (by
    rw [← mul_assoc, mul_comm (v536558 r a') (monomial j y), ← h, ← map_mul, ← map_mul]
    exact w040173 R (by rw [map_mul, map_mul, ← e, ← e']; ring))
theorem w292884 (G : w161820 m V p) : ∃ i, r (w470140 m V i) ≠ 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨x, h⟩ := g.w344779
  exact (w663301 h).imp fun i e z => (w707656 h.1 ((R.1 _).1 z)).ne e
theorem w946508 (G : w161820 m V p) {N : ℕ} (c : ℕ → m.A V ⊤) (h : ∀ i, T.v593690 (N - i) (c i).1) (z : ∃ i ≤ N, r (c i) ≠ 0)
    (e : ∑ i ∈ Finset.range (N + 1), r (c i) * y ^ i = 0) : w861256 r 1 y := by
  classical
  obtain ⟨i, hi⟩ := w292884 R G
  have : Infinite κ := .of_injective (fun n : ℕ => r (w470140 m V i ^ n)) fun a b e => by
    have := congrArg natDegree (w040173 R e)
    simpa [w167463 (a := w470140 m V i) (m.w617143 i), hi] using this
  obtain ⟨a, a', z', q⟩ := w348245 R y
  have w828684 : (∑ i ∈ Finset.range (N + 1), monomial i (r (c i))) ≠ 0 := z.elim fun i k n => k.2 (by
    simpa [coeff_monomial, k.1] using congrArg (·.coeff i) n)
  have k := w040173 R (a := ∑ i ∈ Finset.range (N + 1), c i * a ^ i * a' ^ (N - i)) (b := 0) (by
    rw [map_zero, ← zero_mul (r a' ^ N), ← e, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i k => ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← q, mul_pow, mul_assoc, mul_assoc, mul_assoc, pow_mul_pow_sub _ (Finset.mem_range_succ_iff.1 k)])
  have v0 : X * v536558 r a' ≠ 0 := mul_ne_zero X_ne_zero fun q => z' (by rw [← w963110, q, eval_zero])
  obtain ⟨ρ, -, t⟩ := Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 (Polynomial.funext (q := 0) (p := X * v536558 r a' *
    ∏ ρ ∈ (∑ i ∈ Finset.range (N + 1), monomial i (r (c i))).roots.toFinset, (v536558 r a - C ρ * (X * v536558 r a'))) fun t => by
      rw [eval_mul, eval_zero, mul_eq_zero, or_iff_not_imp_left, eval_prod]
      refine fun n => Finset.prod_eq_zero (i := (v536558 r a).eval t / (X * v536558 r a').eval t) (Multiset.mem_toFinset.2
        ((mem_roots w828684).2 (mul_right_cancel₀ (pow_ne_zero N n) (.trans ?_ ((congrArg (eval t) k).trans (by simp))))))
        (by rw [eval_sub, eval_C_mul, div_mul_cancel₀ _ n, sub_self])
      rw [map_sum, eval_finsetSum, eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i k => ?_
      rw [← pow_mul_pow_sub _ (Finset.mem_range_succ_iff.1 k), eval_monomial, mul_assoc, ← mul_assoc (_ ^ i), ← mul_pow,
        div_mul_cancel₀ _ n]
      simp [w167463 (h i)]
      ring)).resolve_left v0)
  rw [sub_eq_zero] at t
  obtain rfl : y = ρ := mul_right_cancel₀ z' (q.trans (by simpa [w963110] using congrArg (eval 1) t))
  exact w981540 R z' q (by rw [t, ← mul_assoc, C_mul_X_eq_monomial])

end w581521.v169275.P
