import P.M65024
import P.M18062
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w231710
open Matrix Complex w810138 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type} [Fintype X]

def w393554 (c₀ : w529675 g M) (T : w300491 (g + r)) (k : w870640) (o : w570889 r) (ω : w529675 g M → k) (d : w529675 g M → w529675 g M → k) : Prop :=
  ∃ w, (∀ b, (ω b : ℂ) = v974390 M (v918804 T) c₀ 0 w b) ∧ ∀ c c', w228282.co M T (o, c) ≠ 0 → (d c c' : ℂ) = v974390 M (v918804 T) c (w226452 T o) w c'
theorem w029694 {x E : ℝ} (hE : 1 ≤ E) (h0 : 0 ≤ x) (h : x ≤ E) : posLog x ≤ Real.log E := by
  rw [Real.posLog_eq_log_max_one h0]
  exact Real.log_le_log (by positivity) (max_le hE h)
theorem w713358 {ι G : Type} [Field G] [CharZero G] (K : Subfield G) {x : ι → G} (h : ∀ i, x i ∈ K)
    (P : MvPolynomial ι ℚ) : aeval x P ∈ K := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, eq_ratCast]; exact SubfieldClass.ratCast_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (h i)
theorem w841299 {k : w870640} (v : AbsoluteValue k ℝ) (V : ValuationSubring ℂ) (h : ∀ p : k, (p : ℂ) ∈ V ↔ v p ≤ 1) {z : k}
    (e : V.valuation (z : ℂ) = 1) : v z = 1 := by
  have z0 : z ≠ 0 := by
    rintro rfl
    simp at e
  have a := (h z⁻¹).1 ((V.valuation_le_one_iff _).1 (by
    rw [show ((z⁻¹ : k) : ℂ) = (z : ℂ)⁻¹ from rfl, map_inv₀, e, inv_one]))
  rw [map_inv₀] at a
  exact le_antisymm ((h z).1 ((V.valuation_le_one_iff _).1 e.le)) ((inv_le_one₀ (v.pos z0)).1 a)

variable {S : w334845} {D : w704127 S (w570889 r) (w529675 g M) X} {T : ℕ → w300491 (g + r)} {𝒟 : w529675 g M → w529675 g M → w529675 g M → w785210 g M}
theorem w528174.v714144 (L : w528174 D T 𝒟) (χ m) {c : w570889 r → w529675 g M} (h : w228282.co M (T m) (none, c none) ≠ 0) : (D.v714144 χ c m : ℂ) =
    ∏ μ, (w228282.co M (T m) (some μ, c (some μ)) / w228282.co M (T m) (none, c none)) ^ D.e χ (some μ) := by
  have e := w453208 (fun o => w228282.co M (T m) (o, c o)) _ (L.sum χ) h
  rw [Fintype.prod_option, div_self h, _root_.one_zpow, one_mul] at e
  rw [e]
  change algebraMap (S.k m) ℂ (D.l χ m * (∏ o, D.x o (c o) ^ D.e χ o) m) = _
  rw [Finset.prod_apply, map_mul, map_prod]
  refine (congrArg (· * _) (L.l χ m)).trans (Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun o _ => ?_))
  rw [Pi.pow_apply, map_zpow₀, ← mul_zpow]
  exact congrArg (· ^ _) ((congrArg (_ * ·) (L.x o _ m)).trans (mul_div_cancel₀ _ (L.ne m o)))

theorem w528174.v014755 (L : w528174 D T 𝒟) (tan : w759575 g M) (w177334 : w564309) (h4 : 4 ∣ M) (hM : 0 < M) {𝔲 : Sub r} (ho : ↑D.k₀ = S.o)
    (alg : ∀ x, IsAlgebraic D.k₀ (w721260 S x) → w721260 S x ∈ D.k₀) (w641148 : ∀ a ∈ D.K, a ∈ S.v129527) (pos : ∃ j, D.gen j ∉ D.k₀)
    (wt : (∀ m, @w654877 (S.k m) (S.w086941 m) (D.w757149 m) (D.w m)) ∧ Tendsto (fun m => D.w m / S.h m) S.𝒰 (𝓝 0))
    (nz : ∀ j m m', w228282.co M (T m) j ≠ 0 → w228282.co M (T m') j ≠ 0) (rel : ∀ m, D.Rel m = w393554 (D.c₀ none) (T m) (S.k m))
    (w757149 : ∀ m, D.w757149 m = v261831 M 𝔲 (T m)) (pp : ∀ χ, w728383 𝔲 (D.e χ)) : D.v364617 where
  o := ho
  alg := alg
  w641148 := w641148
  pos := pos
  one := L.v122109
  nz o c m m' h := L.v588512.2 (nz _ _ _ (L.v588512.1 h))
  w730204 χ m h := Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (L.ne m o)) ((L.l χ m).symm.trans (congrArg _ h))
  w220534 := L.w220534
  wt := wt
  w630743 := ⟨_, fun o c b => w713358 D.K.toSubfield (w673593 (· ∈ D.K) (D.K.algebraMap_mem ⟨_, L.w220534.1⟩)
    (fun e => ⟨D.K.algebraMap_mem ⟨_, L.w220534.2 e⟩, D.K.algebraMap_mem ⟨_, inv_mem (L.w220534.2 e)⟩⟩) (fun _ => zero_mem _)
    fun e => w704127.w809505 (.inl (o, e))) _, fun δ => (L.v075571 tan δ).elim fun _ G => L.w630743 G⟩
  w367541 δ h o c hc := (L.v075571 tan δ).elim fun _ G => L.w367541 G h o fun m => nz _ _ _ (L.v588512.1 hc)
  w484229 δ o ω d h1 h2 := by
    obtain ⟨Δ, G⟩ := L.v075571 tan δ
    have a1 := eventually_all.2 fun b => Germ.coe_eq.1 ((h1 b).trans (L.v407895 G o b))
    have a2 := eventually_all.2 fun c => eventually_all.2 fun c' => eventually_imp_distrib_left.2
      fun h : ∀ m, w228282.co M (T m) (o, c) ≠ 0 => Germ.coe_eq.1 ((h2 c c').trans (L.v608009 G o h c'))
    filter_upwards [a1, a2] with m a1 a2
    rw [rel]
    exact ⟨_, a1, fun c c' h => a2 c c' fun m' => nz _ _ _ h⟩
  w587713 := by
    obtain ⟨n, hn⟩ := w177334 g M h4 hM
    refine ⟨n * (2 + Fintype.card (w529675 g M) * 2), fun m v E o c hE h2 hu hc hb => ?_⟩
    have w465394 : 0 < E := zero_lt_one.trans_le hE.1
    obtain ⟨A, a1, a2⟩ := hn (v918804 (T m)) (L.mem m).2 (S.k m) (D.c₀ none) c (w226452 (T m) o) (D.u · m)
      (fun c' => D.x o c' m / D.x o c m) v (Real.log E) (L.ζ m ▸ (D.ζ m).2) (w521492 (M := M) (L.mem m).1 _ ▸ L.ne m none)
      (L.w286277.2 (L.v588512.1 hc)) (fun c' => ⟨L.u c' m, L.w760160 o c c' m, hb c'⟩) (Real.log_nonneg hE.1)
      (by rw [Real.exp_log w465394]; exact hE.2)
    refine ⟨A, fun b c' => (a1 b c').trans ?_, fun ω d h b => ?_⟩
    · have w747348 := w029694 hE.1 (v.nonneg _) h2
      have w583709 := Finset.sum_le_card_nsmul Finset.univ _ _ fun e _ =>
        add_le_add (w029694 hE.1 (v.nonneg _) (hu e).1) (w029694 hE.1 (v.nonneg _) (hu e).2)
      rw [nsmul_eq_mul, Finset.card_univ] at w583709
      rw [← Real.le_log_iff_exp_le (pow_pos w465394 _), Real.log_pow, Nat.cast_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((add_le_add (add_le_add le_rfl w747348) w583709).trans (le_of_eq ?_)) (Nat.cast_nonneg _)
      push_cast
      ring
    · rw [rel] at h
      obtain ⟨w, r1, r2⟩ := h
      refine Subtype.ext ((r1 b).trans ((a2 w b).trans ((map_sum (algebraMap (S.k m) ℂ) _ _).trans
        (Finset.sum_congr rfl fun c' _ => ?_)).symm))
      rw [← r2 c c' (L.v588512.1 hc)]
      rfl
  tor m v c χ V hb hV h := by
    refine w841299 v V hV ?_
    by_contra hn
    rw [L.v714144 χ m (L.v588512.1 (hb none).1)] at hn
    refine h (w757149 m ▸ ⟨_, c, fun Z w512847 => ?_, fun o c' => ?_, hn⟩)
    · have := (pp χ).2 Z w512847
      rwa [Fintype.sum_option, Option.elim_none, mul_zero, zero_add] at this
    · have := (V.valuation_le_one_iff _).2 ((hV _).2 ((hb o).2 c'))
      rwa [L.w719675, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (L.v588512.1 (hb o).1)))] at this

theorem w528174.fin (L : w528174 D T 𝒟) (hD : D.v364617) [Nonempty (w529675 g M)] (h0 : v019152) (w730566 : w661951) (w290733 : w590347) (flow : w499508)
    (tan : w759575 g M) (K : Subfield ℂ) (hK : ∀ a ∈ K, v387176 S.𝒰 (fun _ => a) ∈ D.k₀)
    (h : ∀ m (Δ : w300491 (g + r)) (Z : w300491 r), Δ.IsSymm → v918804 Δ = 0 → Z.IsSymm → (∀ f : MvPolynomial (w247873 g r M ⊕ X) K,
      (∀ m, aeval (w902116 D.c₀ D.e (T m)) f = 0) → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (w902116 D.c₀ D.e (w754461 (T m) Δ Z s)) f = 0) →
      ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), w902116 D.c₀ D.e (w754461 (T m) Δ Z s) j = w902116 D.c₀ D.e (T m) j) : False := by
  obtain ⟨δ, ⟨j, hj⟩, h1, h2⟩ := hD.v537254 h0 w730566 w290733
  obtain ⟨Δ, G⟩ := L.v075571 tan δ
  obtain ⟨Z, w512847, tr, ev⟩ := L.v239065 G flow K hK h1 h2
  have := w194181 (d := 0) (tr j) (ev.mono fun m hm => (hasDerivAt_const _ _).congr_of_eventuallyEq
    (h m _ _ (G.1 m).1 (G.1 m).2 (w512847 m) hm j))
  simp only [w486723, map_zero] at this
  rcases j with p | χ
  · exact hj ((congrArg δ (w254167 (L.x p.1 p.2))).trans this)
  · exact hj ((congrArg δ (w254167 (L.l χ))).trans this)

end w228282.w642562.w231710
