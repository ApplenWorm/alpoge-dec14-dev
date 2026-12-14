import P.M88544

set_option autoImplicit false
noncomputable section
namespace w810138.w250134
open Polynomial

variable {L : Type} [Field L] [CharZero L] {n : ℕ} {T : Fin (n + 1) → L} {O : ValuationSubring L}

theorem w475784 {V : ValuationSubring L} {w : L} (h0 : w ≠ 0) (h : w ∈ V) (h' : w⁻¹ ∈ V) : V.valuation w = 1 :=
  ((V.valuation_le_one_iff _).2 h).eq_or_lt.resolve_right fun l =>
    (V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 l)).elim h0 fun e => e h'

theorem w746376 {σ : Type} {x : σ → L} {V : ValuationSubring L} {γ : V.ValueGroup} (hγ : 1 ≤ γ)
    (h : ∀ i, V.valuation (x i) ≤ γ) {J : MvPolynomial σ ℤ} {C : ℕ} (w513829 : J.totalDegree ≤ C) :
    V.valuation (w059768 x J) ≤ γ ^ C := by
  conv_lhs => rw [J.as_sum, map_sum]
  refine V.valuation.map_sum_le fun μ hμ => ?_
  rw [w576856, MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  refine (mul_le_of_le_one_left' (w557157 _ _)).trans ((Finset.prod_le_prod' (g := fun i => γ ^ μ i) fun i _ => by
    rw [map_pow]; exact pow_le_pow_left' (h i) _).trans ?_)
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ hγ ((MvPolynomial.le_totalDegree hμ).trans w513829)

def w164613 (T : Fin (n + 1) → L) (w a : L) : Prop :=
  ∀ V : ValuationSubring L, (∀ i, T i ∈ V) → (∀ q : ℚ, (q : L) ∈ V) → w⁻¹ ∈ V → a ∈ V

variable (δ : Derivation ℤ L L)

theorem w672391 {V : ValuationSubring L} (h1 : ∀ i, T i ∈ V) (h2 : ∀ q : ℚ, (q : L) ∈ V) (h3 : ∀ i, δ (T i) ∈ V)
    (x : MvPolynomial (Fin (n + 1)) ℚ) : δ (w482091 T x) ∈ V := by
  induction x using MvPolynomial.induction_on with
  | C a => simp [w150280]
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, δ.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (w013606 V h1 h2 p) (by simpa using h3 i)) (mul_mem (w013606 V h1 h2 _) hp)

variable [IsAlgClosed L] [Algebra.IsAlgebraic (v436134 T) L]

theorem w164613.v905798 {w a : L} (hw : w ∈ v436134 T) (h : w164613 T w a) (g : L ≃ₐ[v436134 T] L) : w164613 T w (g a) := fun V h1 h2 h3 =>
  ValuationSubring.mem_comap.1 (h (V.comap (g : L →+* L)) (fun i => w570603 g (w176578 T i) (h1 i))
    (fun q => w570603 g (SubfieldClass.ratCast_mem _ q) (h2 q)) (w570603 g (inv_mem hw) h3))

theorem w032248 {K : Type} [Field K] [CharZero K] [Algebra K L] [Algebra.IsAlgebraic K L] (b : L) :
    ∃ s : Multiset L, aeval b (derivative (minpoly K b)) = (s.map (b - ·)).prod ∧
      ∀ x, x ∈ s ↔ x ≠ b ∧ ∃ g : L ≃ₐ[K] L, g b = x := by
  classical
  have := w732734 (K := K) (L := L)
  have hi : IsIntegral K b := Algebra.IsIntegral.isIntegral b
  have hm := (minpoly.monic hi).map (algebraMap K L)
  have hr : ∀ x, x ∈ ((minpoly K b).map (algebraMap K L)).roots ↔ ∃ g : L ≃ₐ[K] L, g b = x := fun x => by
    rw [mem_roots hm.ne_zero, IsRoot, eval_map_algebraMap]
    exact ⟨minpoly.exists_algEquiv_of_root' hi.isAlgebraic, by
      rintro ⟨g, rfl⟩; rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have e := (IsAlgClosed.splits _).eval_root_derivative hm ((hr b).2 ⟨1, rfl⟩)
  rw [derivative_map, eval_map_algebraMap] at e
  exact ⟨_, e, fun x => by
    rw [(nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable K b))).mem_erase_iff, hr]⟩

theorem w164613.w107538 (hT : AlgebraicIndependent ℚ T) (hδ : ∀ i, δ (T i) ∈ w455416 T) {W : MvPolynomial (Fin (n + 1)) ℚ}
    (hW : W ≠ 0) {w216463 : IntermediateField (v436134 T) L} [FiniteDimensional (v436134 T) w216463] (hS : v405171 T w216463 (w482091 T W))
    (a : w216463) (ha : w164613 T (w482091 T W) a) : w164613 T (w482091 T W) (δ a) := by
  classical
  intro V h1 h2 h3
  have hF := w095943 (y := T) hT fun _ => .inl rfl
  have hw : w482091 T W ∈ v436134 T := w013606 _ (w176578 T) (SubfieldClass.ratCast_mem _) W
  have u := w475784 (hF.v164908 hW) (w013606 V h1 h2 W) h3
  have w732350 := w672391 δ h1 h2 fun i => w034976.1 (hδ i) V h1
  have w635076 : ∀ c : v436134 T, w164613 T (w482091 T W) c → δ c ∈ V := fun c hc => by
    obtain ⟨m, hm⟩ := hF.clear w470339 (a := (c : L)) hW fun π hπ d => by
      obtain ⟨V', hV⟩ := w190813 _ L _ π hF.inj hπ
      refine ⟨V', hV, fun g => hc.v905798 hw g V' (fun i => by simpa using (hV (MvPolynomial.X i)).1)
        (fun q => by simpa using (hV (MvPolynomial.C q)).1) ?_⟩
      rw [← V'.valuation_le_one_iff, map_inv₀, hV.v791575 d, inv_one]
    obtain ⟨x, hx⟩ := hF.w298752 (b := ⟨_, mul_mem (pow_mem hw m) c.2⟩) hm
    change _ = w482091 T W ^ m * (c : L) at hx
    have := sub_mem (w732350 x) (mul_mem (hc V h1 h2 h3) (w732350 (W ^ m)))
    rw [hx, δ.leibniz, map_pow (w482091 T), smul_eq_mul, smul_eq_mul, add_sub_cancel_right] at this
    exact w616424 (by rw [map_pow, u, one_pow]) this
  have key : ∀ b : w216463, w164613 T (w482091 T W) b → (∀ ι ∈ Finset.univ.erase w216463.val, V.valuation (b - ι b) = 1) → δ b ∈ V := by
    intro b hb hs
    obtain ⟨s, e, hs'⟩ := w032248 (K := v436134 T) (b : L)
    have u' : V.valuation (aeval (b : L) (derivative (minpoly (v436134 T) (b : L)))) = 1 := by
      rw [e, map_multiset_prod, Multiset.map_map]
      refine Multiset.prod_eq_one fun x hx => ?_
      obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨ne, g, rfl⟩ := (hs' ρ).1 hρ
      exact hs (w398963 w216463 g) (Finset.mem_erase.2 ⟨fun e => ne (AlgHom.congr_fun e b), Finset.mem_univ _⟩)
    rw [← V.valuation_le_one_iff, w678131 (K := v436134 T) δ, map_div₀, u', div_one, Valuation.map_neg]
    exact w232817 _ (fun c => δ (algebraMap (v436134 T) L c)) ((V.valuation_le_one_iff _).2 (hb V h1 h2 h3)) fun i =>
      (V.valuation_le_one_iff _).2 (w635076 _ fun V' a1 a2 a3 => v616541 V'.toSubring (fun g => hb.v905798 hw g V' a1 a2 a3) i)
  have cl : ∀ (x y : w216463) (m : ℕ), w164613 T (w482091 T W) x → w164613 T (w482091 T W) y → w164613 T (w482091 T W) (x - m * y : w216463) :=
    fun x y m hx hy V' a1 a2 a3 => by
      simpa using sub_mem (hx V' a1 a2 a3) (mul_mem (natCast_mem V' m) (hy V' a1 a2 a3))
  obtain ⟨y, hy, w223984, y2⟩ := v248192 (v := V.valuation) (fun m hm => w475784 (Nat.cast_ne_zero.2 hm) (natCast_mem V m)
      (by simpa using h2 (m : ℚ)⁻¹)) (fun x : w216463 => w164613 T (w482091 T W) x) (fun V' _ _ _ => zero_mem V') cl
    (fun (ι : w216463 →ₐ[v436134 T] L) x => x - ι x) (fun ι x y m => by simp; ring) (fun ι x hx => by
      obtain ⟨g, hg⟩ := w386903 w216463 ι
      exact (V.valuation_le_one_iff _).2 (sub_mem (hx V h1 h2 h3) (hg x ▸ hx.v905798 hw g V h1 h2 h3)))
    (Finset.univ.erase w216463.val) fun ι hι => by
      obtain ⟨b, w747348, w583709⟩ := hS V h1 h2 u w216463.val ι (Finset.ne_of_mem_erase hι).symm
      exact ⟨b, fun V' a1 a2 _ => w160371.1 w747348 V' a1 a2, w583709⟩
  obtain ⟨m, hm⟩ := y2 a ha
  have := add_mem (key _ (cl a y m ha hy) hm) (mul_mem (natCast_mem V m) (key y hy w223984))
  simpa using this

theorem Over.v341924 (hT : AlgebraicIndependent ℚ T) (hO : Over (w059768 T) (MvPolynomial.X 0) O) (d0 : δ (T 0) = T 0)
    (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) : (∀ b : v436134 T, ∃ c, δ (algebraMap (v436134 T) L b) = algebraMap (v436134 T) L c) ∧
      (∀ a, O.valuation (δ a) ≤ O.valuation a) ∧ ∀ a, O.valuation a ≤ 1 → O.valuation (δ a) < 1 := by
  have h := hO.v116123 hT
  have hκ := w042532 (w920400 hT)
  have hF := h.w348245 hκ h.lt (w176578 T 0) (c := 1) (by simp)
  have hX := h.over hκ h.lt
  have w732350 := w173998 δ (fun x => w066852 δ d1 (hκ.k x)) d0
  have hL := (w065117 hT hO).v341924 δ (hX.v222264 hF prime_X δ (fun x => w732350 x ▸ (hX _).1) (by rw [w031023, d0]))
  exact ⟨hF.w107538 δ fun x => ⟨_, w732350 x⟩, hL, fun a => w806223 δ (w065117 hT hO).nat hL
    (hX.w554710 hF prime_X δ fun x => w732350 x ▸ (hX _).2.2 (dvd_mul_right _ _))⟩

theorem w827130 {K L : Type} [Field K] [Field L] [Algebra K L] {E : IntermediateField K L} [FiniteDimensional K E]
    {a : L} (ha : a ∈ E) : (minpoly K a).natDegree ≤ Module.finrank K E := by
  have := minpoly.natDegree_le (A := K) (⟨a, ha⟩ : E)
  rwa [IntermediateField.minpoly_eq] at this

omit [IsAlgClosed L] [Algebra.IsAlgebraic (v436134 T) L] in
theorem w242273 {w216463 : IntermediateField (v436134 T) L} [FiniteDimensional (v436134 T) w216463] {a : L} (ha : a ∈ w216463) :
    v957260 T a ≤ Module.finrank (v436134 T) w216463 := w827130 ha

theorem w526082 (ext : w745613) (refl : w929370) (h4 : w836303) (w911673 : w009958) (hT : IsTranscendenceBasis ℚ T) (d0 : δ (T 0) = T 0)
    (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) {w216463 : IntermediateField (v436134 T) L} [FiniteDimensional (v436134 T) w216463] {N C : ℕ}
    (hN : Module.finrank (v436134 T) w216463 = N) {J : MvPolynomial (Fin (n + 1)) ℤ} (w513829 : ¬ MvPolynomial.X 0 ∣ J)
    (hC : J.totalDegree ≤ C) (hS : v405171 T w216463 (T 0 * w059768 T J)) (hO : Over (w059768 T) (MvPolynomial.X 0) O)
    {B : Finset (w216463 →ₐ[v436134 T] L)} (hB : v795985 O B) (g : (w216463 →ₐ[v436134 T] L) → L ≃ₐ[v436134 T] L) (hg : ∀ ι (a : w216463), g ι a = ι a)
    (Δ : MvPolynomial (Fin (n + 1)) ℤ) {f : L} (w413455 : f ∈ w216463) {D D₁ e k : ℕ} {B₀ B₁ : ℝ} (w277002 : 1 ≤ B₀) (w747348 : 1 ≤ B₁)
    (hf : w357067 T f D B₀) (hΔ : w357067 T (T 0 ^ e * w059768 T Δ * w026565 δ (w156585 N k) f) D₁ B₁) :
    ∃ (c : L) (G : MvPolynomial (Fin n) ℚ) (F : MvPolynomial (Fin n) ℤ),
      O.valuation (∑ ι ∈ B, g ι (w026565 δ (w156585 N k) f) / T 0 ^ k - c) < 1 ∧ (∀ i, G.degreeOf i ≤ D + (C + 1) * k) ∧
      w482091 (w580876 T) G = w059768 (w580876 T) (w450000 n J) ^ k * c ∧ w418758 F D₁ (N * (N * (2 * B₁) ^ N)) ∧
      w059768 (w580876 T) F = w059768 (w580876 T) (w450000 n Δ) * c := by
  classical
  have h := hO.v116123 hT.1
  have d := w065117 hT.1 hO
  have hy := w920400 hT.1
  have hκ := w042532 hy
  obtain ⟨hK, hL, hL'⟩ := hO.v341924 δ hT.1 d0 d1
  have st : ∀ a (e m : ℕ), a ∈ w216463 → e * δ a - m * a ∈ w216463 := fun a e m ha =>
    sub_mem (mul_mem (natCast_mem _ e) (w088531 δ hK w216463 ha)) (mul_mem (natCast_mem _ m) ha)
  have w740717 : ∀ i, T i ∈ w216463 := fun i => w216463.algebraMap_mem ⟨T i, w176578 T i⟩
  set x := w026565 δ (w156585 N k) f with hx
  have w374815 : x ∈ w216463 := w217356 δ _ st _ w413455
  have w726451 : ∀ g : L ≃ₐ[v436134 T] L, O.valuation (g x) ≤ O.valuation (T 0) ^ k := fun g => by
    rw [hx, ← w862795 δ g (w778900 δ hK g)]
    refine d.v847465 δ d0 hL hL' (fun a => ∃ b ∈ w216463, a = g b) ?_ ?_ k ⟨f, w413455, rfl⟩
      ((O.valuation_le_one_iff _).2 (hO.w455416 (hf.v905798 g).1))
    · rintro _ e m ⟨b, hb, rfl⟩
      exact ⟨_, st b e m hb, by simp only [w778900 δ hK g, map_sub, map_mul, map_natCast]⟩
    · rintro _ ⟨b, hb, rfl⟩
      rw [minpoly.algEquiv_eq, ← hN]; exact w242273 hb
  have w507285 : ∀ g : L ≃ₐ[v436134 T] L, g (x / T 0 ^ k) = g x / T 0 ^ k := fun g => by rw [map_div₀, map_pow, w521144]
  have w848893 : ∀ g : L ≃ₐ[v436134 T] L, g x / T 0 ^ k ∈ O := fun g => by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow]; exact div_le_one_of_le₀ (w726451 g) zero_le
  set A := ∑ ι ∈ B, g ι x / T 0 ^ k with hA
  have w925767 : A ∈ O := sum_mem fun ι _ => w848893 _
  obtain ⟨c, hc, l⟩ : ∃ c ∈ v436134 (w580876 T), O.valuation (A - c) < 1 := by
    obtain ⟨b, hb⟩ := d.v343061 hB 1 ⟨_, div_mem w374815 (pow_mem (w740717 0) k)⟩ fun σ => by rw [← hg, w507285]; exact w848893 _
    simp only [← hg, w507285, pow_one] at hb
    have hb' : O.valuation (A - b) < 1 := hb.trans_lt d.lt
    obtain ⟨c, hc, l⟩ := h.w850033 hκ b (by simpa using sub_mem w925767 ((O.valuation_le_one_iff _).1 hb'.le))
    exact ⟨c, hc, by simpa using O.valuation.map_add_lt hb' l⟩
  have w847787 : J ≠ 0 := by rintro rfl; exact w513829 (dvd_zero _)
  have jJ : w059768 T J ≠ 0 := (w042532 hT.1).v164908 w847787
  have w868058 : w059768 T J ∈ v436134 T := w713358 _ (w176578 T) J
  have w169351 : w164613 T (T 0 * w059768 T J) x := by
    have e : T 0 * w059768 T J = w482091 T (MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X 0 * J)) := by
      rw [w311250, MvPolynomial.aeval_map_algebraMap, map_mul, MvPolynomial.aeval_X, w576856]
    have w492572 : MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X 0 * J) ≠ 0 := fun e' =>
      mul_ne_zero h.ne jJ (by rw [e, e', map_zero])
    rw [e] at hS ⊢
    refine (w217356 δ (fun a => a ∈ w216463 ∧ w164613 T _ a) (fun a e m ha => ⟨st a e m ha.1, fun V a1 a2 a3 => ?_⟩) _
      ⟨w413455, fun V a1 _ _ => w034976.1 hf.1 V a1⟩).2
    refine sub_mem (mul_mem (natCast_mem _ e) (w164613.w107538 δ hT.1 (fun i => ?_) w492572 hS ⟨a, ha.1⟩ ha.2 V a1 a2 a3))
      (mul_mem (natCast_mem _ m) (ha.2 V a1 a2 a3))
    by_cases hi : i = 0
    · rw [hi, d0]; exact w237514 T 0
    · rw [d1 i hi]; exact zero_mem _
  have w271445 := hκ.v164908 (w642267 w513829)
  have w591753 : ∀ V : ValuationSubring L, (∀ x, w482091 (w580876 T) x ∈ V) → T 0 ∈ V → ∀ i, T i ∈ V := fun V a1 a2 =>
    Fin.cases a2 fun i => by simpa using a1 (MvPolynomial.X i)
  obtain ⟨G, hG⟩ := h.v798554 δ (w095943 (y := w580876 T) hy fun _ => .inl rfl) w470339 d0 d1 w868058 (hκ.k _) w271445 (hO.w620971 J)
    (fun V a1 a2 => w713358 V (w591753 V a1 a2) J) (fun V a1 a2 => w034976.1 hf.1 V (w591753 V a1 a2)) (w156585 N k) k
    (fun V a1 a2 a3 => w169351 V (w591753 V a1 a2) (fun q => by simpa using a1 (MvPolynomial.C q)) a3) w726451 B g hc l
  obtain ⟨r1, r2⟩ := refl _ L (w580876 T) hy
  set p := ∏ i, (w580876 T i)⁻¹ with hp
  have w794211 : p ∈ v436134 (w580876 T) := prod_mem fun i _ => inv_mem (w176578 _ i)
  have p0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hy.ne_zero i)
  have pu := h.one p w794211 p0
  have gp : ∀ (g : L ≃ₐ[v436134 T] L), g (w026565 δ (w156585 N k) (p ^ D * f)) = p ^ D * g x := fun g => by
    have : g p = p := g.commutes ⟨p, w470813 T w794211⟩
    rw [w648725 δ (w066852 δ d1 (pow_mem w794211 D)), map_mul, map_pow, this]
  have inf : ∀ V : ValuationSubring L, (∀ x, w482091 (fun i => (w580876 T i)⁻¹) x ∈ V) → T 0 ∈ V →
      p ∈ V ∧ (∀ i, T i * p ∈ V) ∧ w059768 T J * p ^ C ∈ V ∧ p ^ D * f ∈ V := fun V a1 a2 => by
    have a3 : ∀ i, (w580876 T i)⁻¹ ∈ V := fun i => by simpa using a1 (MvPolynomial.X i)
    have w119351 : p ∈ V := prod_mem fun i _ => a3 i
    have w560602 : ∀ i, T i * p ∈ V := Fin.cases (mul_mem a2 w119351) fun i => by
      rw [hp, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_inv_cancel_left₀ (hy.ne_zero i)]
      exact prod_mem fun i _ => a3 i
    have vp : 0 < V.valuation p := zero_lt_iff.2 (V.valuation.ne_zero_iff.2 p0)
    have g1 : 1 ≤ (V.valuation p)⁻¹ := (one_le_inv₀ vp).2 ((V.valuation_le_one_iff _).2 w119351)
    have g2 : ∀ i, V.valuation (T i) ≤ (V.valuation p)⁻¹ := fun i => by
      rw [← one_mul (V.valuation p)⁻¹, le_mul_inv_iff₀ vp, ← map_mul]; exact (V.valuation_le_one_iff _).2 (w560602 i)
    have w731638 : ∀ (a : L) (m : ℕ), V.valuation a ≤ (V.valuation p)⁻¹ ^ m → a * p ^ m ∈ V := fun a m ha => by
      rw [← V.valuation_le_one_iff, map_mul, map_pow]
      exact (mul_le_mul' ha le_rfl).trans_eq (by rw [← mul_pow, inv_mul_cancel₀ vp.ne', one_pow])
    exact ⟨w119351, w560602, w731638 _ _ (w746376 g1 g2 hC), mul_comm f _ ▸ w731638 _ _ ((w911673 _ L T hT f D B₀ w277002).1 hf V _ g1 g2)⟩
  obtain ⟨G', hG'⟩ := h.v798554 δ (w095943 (y := w580876 T) r1 fun _ => .inr rfl) w470339 d0 d1 (f := p ^ D * f) (c := p ^ D * c)
    (mul_mem w868058 (pow_mem (w470813 T w794211) (C + 1))) (mul_mem (hκ.k (w450000 n J)) (pow_mem w794211 (C + 1)))
    (mul_ne_zero w271445 (pow_ne_zero _ p0)) (by rw [← sub_mul, map_mul, map_pow, pu, one_pow, mul_one]; exact hO.w620971 J)
    (fun V a1 a2 => by rw [pow_succ, ← mul_assoc]; exact mul_mem (inf V a1 a2).2.2.1 (inf V a1 a2).1)
    (fun V a1 a2 => (inf V a1 a2).2.2.2) (w156585 N k) k
    (fun V a1 a2 a3 => by
      obtain ⟨w674330, w399631, w514551, -⟩ := inf V a1 a2
      have z0 := h.ne
      have w532452 : p⁻¹ ∈ V := by
        convert mul_mem (mul_mem a2 w514551) a3 using 1; field_simp; ring
      rw [w648725 δ (w066852 δ d1 (pow_mem w794211 D))]
      refine mul_mem (pow_mem w674330 D) (w169351 V (fun i => ?_) (fun q => by simpa using a1 (MvPolynomial.C q)) ?_)
      · simpa [p0] using mul_mem (w399631 i) w532452
      · convert mul_mem (pow_mem w674330 (C + 1)) a3 using 1; field_simp)
    (fun g => by rw [gp, map_mul, map_pow, pu, one_pow, one_mul]; exact w726451 g) B g (mul_mem (pow_mem w794211 D) hc) (by
      simp only [gp, mul_div_assoc, ← Finset.mul_sum]
      rwa [← mul_sub, map_mul, map_pow, pu, one_pow, one_mul])
  have w795580 := (r2 G (D + (C + 1) * k)).2 ⟨G', by
    rw [← w311250, ← w311250, hG, hG']; ring⟩
  have w986238 : T 0 ^ (e + k) * (w059768 T Δ * (x / T 0 ^ k)) = T 0 ^ e * w059768 T Δ * x := by
    have := h.ne; field_simp; ring
  have ga : ∀ g : L ≃ₐ[v436134 T] L, g (w059768 T Δ * (x / T 0 ^ k)) = w059768 T Δ * (g x / T 0 ^ k) := fun g => by
    rw [map_mul, w507285, (w042532 hT.1).v905798]
  have w627666 : w059768 T Δ * (x / T 0 ^ k) ∈ w455416 T := w925199.2 ((w042532 hT.1).w110703 (MvPolynomial.X 0) (e + k)
    (by rw [← w925199, w576856, MvPolynomial.aeval_X, w986238]; exact hΔ.1) fun π hπ w269440 =>
      ⟨O, hO.v084743 MvPolynomial.X_prime hπ w269440, fun g => ga g ▸ mul_mem (hO Δ).1 (w848893 g)⟩)
  have dl := (w242273 (mul_mem (w713358 w216463 w740717 Δ) (div_mem w374815 (pow_mem (w740717 0) k)))).trans_eq hN
  have s1 := ((h4 _ L T hT _ D₁ B₁ w747348).2.2 0 (e + k) w627666 (w986238 ▸ hΔ)).mono le_rfl (B' := N * (2 * B₁) ^ N)
    (mul_le_mul (Nat.cast_le.2 dl) (pow_le_pow_right₀ (by linarith) dl) (by positivity) (by positivity))
  have w010438 : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (v436134 T) w216463 L).trans hN)
  have s2 := (w357067.v078602 B fun ι _ => s1.v905798 (g ι)).mono le_rfl (B' := N * (N * (2 * B₁) ^ N))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w010438) (by positivity))
  simp only [ga, ← Finset.mul_sum] at s2
  have w079641 : O.valuation (w059768 T Δ * A - w059768 (w580876 T) (w450000 n Δ) * c) < 1 := by
    rw [show w059768 T Δ * A - w059768 (w580876 T) (w450000 n Δ) * c = (w059768 T Δ - w059768 (w580876 T) (w450000 n Δ)) * A + w059768 (w580876 T) (w450000 n Δ) * (A - c)
      by ring]
    refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 w925767)) (hO.w620971 Δ)
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h.v509008 (hκ.k _)))) l
  obtain ⟨F, hF⟩ := h.w341322 hκ h.lt ((w912447 _).2 fun V hV => w034976.1 s2.1 V
    (Fin.cases (by simpa using hV X) fun i => by simpa using hV (Polynomial.C (MvPolynomial.X i))))
    (mul_mem (hκ.k _) hc) w079641
  exact ⟨c, G, F, l, w795580, hG, h.w609506 ext hT.1 s2 (hF ▸ w079641), hF⟩

end w810138.w250134
