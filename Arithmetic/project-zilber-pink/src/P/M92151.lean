import P.M51744
import P.M34373
import P.M71761

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix w581521.L w581521.w209888 w581521.E w581521.E.w344946 w581521.Top.U Module w581521.w234091 IsUltrametricDist Filter Topology
open w581521.E.w590302 hiding w600122 w101144
open scoped w581521.E.w590302
open W (w748115 w039537 v699051)
open w692049 (w962158)
open Algebra (adjoin)
section
variable {l : ℕ} [Fact l.Prime] {D₀ D : w063846} {ι : w271790 D₀ D} {C : D₀.v410370} {k : w870640} {y : w295602 D₀.n ℝ} {g : w427199 D₀.n ℚ_[l]}
theorem w598620 (w553964 : w938007) (n : ∀ u, v419327 C k y u → w217210 (l ^ 2) (u (l ^ 2)) 1) (m : g ∈ w611110 l C k y) :
    ∃ a, w435135 D₀.L g a ∧ g ∈ adjoin ℚ_[l] {ad D₀.L ℚ_[l] a} :=
  let ⟨⟨a, p⟩, q⟩ := w553964 _ D₀.L l g ⟨_, D₀.mem⟩ (w098861 m)
  ⟨a, p, (q a p).2.2 (w996636 (j := 0) (w226874 (fun u v => ⟨_, v023688 2, dvd_rfl, n u v⟩) m))⟩
theorem w039984 (x : w060009 ι) {u : v508713 D₀.n l} (a : u ∈ w216463 l D₀.L ⊓ w276613 l D₀.L) : ∃ u' ∈ w216463 l D.L ⊓ w276613 l D.L, u'.1 = x.ex _ u.1 :=
  let ⟨u', p, q⟩ := w422817 (x.w719358 a.2.2 (w924134.1 a.1))
  ⟨u', ⟨p, p.1, q ▸ x.w733122 a.2.2⟩, q⟩
theorem w728113 (a : w490593 D₀.L g) (b : w900565 D₀ g) : ∃ u ∈ w216463 l D₀.L ⊓ w276613 l D₀.L, u.1 = g :=
  let ⟨u, p, q⟩ := w422817 a
  ⟨u, ⟨p, p.1, q ▸ w255639.1 b⟩, q⟩
theorem w985132 (w553964 : w938007) (t1 : w700457) (x : w060009 ι) {𝔱} (a : D₀.w668408 𝔱 y) (c : D₀.w481399 𝔱 = 𝔱) {t : w427199 D.n ℚ} (h : w954675 D.L t)
    (f : ∀ a ∈ 𝔱, t *ᵥ ι *ᵥ a = ι *ᵥ a) (n : ∀ u, v419327 C k y u → w217210 (l ^ 2) (u (l ^ 2)) 1) (m : g ∈ w611110 l C k y) :
    Commute (x.ex _ g) (v734540 t) := by
  obtain ⟨b, p, q⟩ := w598620 w553964 n m
  have u := w422026 (U := 𝔱) (y := b) fun s v => LT.A.K.w820623 (w276812 p (w903446 t1 m (w158629 c a.2.2) v))
  rw [c] at u
  have e : v734540 t *ᵥ w246276 ℚ_[l] ι *ᵥ b = w246276 ℚ_[l] ι *ᵥ b := (Submodule.span_le (p := LinearMap.eqLocus ((w246276 ℚ_[l] t).mulVecLin ∘ₗ
    (w246276 ℚ_[l] ι).mulVecLin) (w246276 ℚ_[l] ι).mulVecLin)).2 (Set.image_subset_iff.2 fun s v => show w246276 ℚ_[l] t *ᵥ w246276 ℚ_[l] ι *ᵥ w972854 _ s = w246276 ℚ_[l] ι *ᵥ w972854 _ s by
      rw [w172034, w172034, f s v]) u
  exact (Algebra.commute_of_mem_adjoin_singleton_of_commute (x.w010327 q) ((w473014 (Rat.castHom ℚ_[l]) h _).trans
    (congrArg (ad D.L _ · * _) e))).symm
theorem v576702 {n : ℕ} {L : w148367 n} {γ w g g₀ W : v508713 n l} {r : ℝ} (a : g ∈ w216463 l L) (b : g₀ ∈ w216463 l L) (c : w ∈ w216463 l L) (d : W ∈ w216463 l L)
    (p : ‖g.1 * γ.1 - g₀.1‖ ≤ r) (q : ‖W.1 - w.1‖ ≤ r) : ‖(γ * w * (g⁻¹ * W * (w⁻¹ * (g₀ * w)))⁻¹).1 - 1‖ ≤ r := by
  have k := inv_mem (mul_mem (mul_mem (inv_mem a) d) (mul_mem (inv_mem c) (mul_mem b c)))
  have e : (γ * w).1 - (g⁻¹ * W * (w⁻¹ * (g₀ * w))).1 = g⁻¹.1 * ((g.1 * γ.1 - g₀.1) * w.1 - (W.1 - w.1) * (w⁻¹ * (g₀ * w)).1) := by
    simp only [Units.val_mul, mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left]
    abel
  rw [Units.val_mul, ← (g⁻¹ * W * (w⁻¹ * (g₀ * w))).mul_inv, ← sub_mul, e]
  refine (w962180 k.2.1 _).trans ((w110838 a.2.2 _).trans (w881442 (b := 0) ?_ ?_))
  · rw [sub_zero]; exact (w962180 c.2.1 _).trans p
  · rw [zero_sub, norm_neg]; exact (w962180 (mul_mem (inv_mem c) (mul_mem b c)).2.1 _).trans q
end

set_option maxHeartbeats 1000000 in
theorem w995925 (w236842 : w240050.w980100.w912355) (w293067 : w810138.w883958) (w079641 : w810138.v972529) (sp : w792789) (w338389 : w365847) (t1 : w700457) (w317680 : w001289) (w748634 : w276988) (m0 : v132643)
    (w537118 : E.w416950) (ul : w835103) (w219048 : w631695) (w361913 : w008321) (w553964 : w938007) (w341874 : w551677) (w085426 : w608183.w307487) {S : w911996} (w187560 : w926680.w926431 S) (hm : w678753 S) :
    w690068 S := by
  intro D₀ U₀ y k l _ p v E x w 𝔱 W st D ι ε t W' 𝔥 𝔰 h Z M w180261 _ w894543 w871141 w222759
  classical
  obtain ⟨⟨w942729, ⟨Y, w910061⟩, pl, w395834⟩, ⟨ht, w163234, lt, w785716, w022667, lw', w507647⟩, ⟨⟨ε', w024830, w802353, w118158⟩, w389923, w669414⟩, w941228, fs, w617143, -, w209388, w344057⟩ := w180261
  obtain ⟨w541791⟩ := w099150 w910061 w395834
  have hι : D₀.Hom D ι := ⟨w910061.2.2.1, w910061.2.2.2.1⟩
  obtain ⟨W, kw, rfl⟩ := w728113 (w219975 st) (w245424 w317680 st)
  obtain ⟨W', -, rfl⟩ := w422817 w022667
  have w638097 : w541791.ex _ W.1 = W'.1 := w541791.w623490 kw.2.2 (w255639.1 lw') w507647
  obtain ⟨t, rfl⟩ := w163234.isUnit
  rw [show W'.1 * v734540 t.1 * W'.1⁻¹ = (W' * w608183.w733344 l t * W'⁻¹).1 by rw [← coe_units_inv]; rfl] at w389923 w669414 fs
  have w020806 : t ∈ w608183.Q D := w451526 ht (w723328.2 fun ω u => Matrix.map_injective (Rat.cast_injective (α := ℚ_[l]))
    ((w675402 _ _).trans ((lt ω u).trans (w675402 _ _).symm)))
  have hw : W' ∈ w276613 l D.L := ⟨w022667.1.2, w255639.1 lw'⟩
  have hT := mul_mem (mul_mem hw (w085313 w020806)) (inv_mem hw)
  have w817884 : IsOfFinOrder (W' * w608183.w733344 l t * W'⁻¹).1 := by
    obtain ⟨N, w314287, e⟩ := isOfFinOrder_iff_pow_eq_one.1 w163234
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨N, w314287, ?_⟩
    rw [← Units.val_pow_eq_pow_val, conj_pow, ← map_pow, show t ^ N = 1 from Units.ext e, map_one, mul_one, mul_inv_cancel, Units.val_one]
  have t0 : t ≠ 1 := fun z => w669414.elim fun a u => u (by simp [z])
  obtain ⟨d, dt⟩ : ∃ d, w962158 d t.1 := let ⟨d, A, B, p, q⟩ := w106430 t.1 t.1⁻¹
    ⟨d, p, ((isUnit_iff_isUnit_det _).1 t.isUnit).ne_zero, A, B, q⟩
  obtain ⟨w761905, w899098, w273546, w130284⟩ := st.pt
  obtain ⟨k₁, w456038, w674330, n1⟩ := w341874 D₀ _ k y _ w761905 (v023688 (l := l) 2)
  obtain ⟨k₂, w475049, w399631, w570428⟩ := w341874 D₀ _ k₁ x _ (w445133 w899098 w456038 w674330.2.1) (v023688 (l := l) 2)
  obtain ⟨η, hη⟩ := w302272 (w445133 w674330 w475049 w399631.2.1)
  obtain ⟨k', w303567, -, w514551, -⟩ := (hm D₀ D ι hι).choose_spec y k₂ η (w445133 w674330 w475049 w399631.2.1) hη
  have w219224 := w456038.trans (w475049.trans w303567)
  refine ⟨k', w219224, w514551, fun c X₀ => ?_⟩
  have w597550 := w695490.w597550 sp w942729
  have w585468 := (Fact.out : l.Prime).two_le
  have w573261 : ∀ β ∈ w265173 D l M, β ∈ v642264 D.L ℚ := fun β u => w723328.2 (ul D l M Fact.out w894543 w871141 β u)
  have w942649 := w327887.2 pl.1.2.1
  have c' := w327887.2 w024830.1.2.1
  have b' := (w695490.w002831 one_pos.le).1 w024830.2
  have w707706 : ∀ a ∈ 𝔥, ε' *ᵥ a = a := fun a u =>
    (w202096 w024830.1.1).1 ((w118158.trans_le ((Submodule.span_le (p := LinearMap.range ε'.mulVecLin)).2 fun _ ⟨_, _, _, _, r⟩ => ⟨_, r.symm⟩)) u)
  have w374330 : ∀ g ∈ w611110 l (S.C D₀) k' y, ∀ a ∈ 𝔥, w541791.ex _ g *ᵥ a ∈ 𝔥 := fun g u => w118158.trans_le ((Submodule.span_le
    (p := 𝔥.comap (w541791.ex _ g).mulVecLin)).2 fun _ ⟨ω, q, a, m, r⟩ => w118158.ge (Submodule.subset_span ⟨ω, q, _, w045378 w317680 (w960100 w219224 u) a m, by
      have e := w255639.1 (w329786 w317680 u)
      rw [r, mulVecLin_apply, mulVec_mulVec, w160964.1 (w541791.w733122 e) _ c', ← mulVec_mulVec, mulVec_mulVec _ (w541791.ex _ g),
        w255639.2 (w541791.w733122 e) ω q, ← mulVec_mulVec, mulVec_mulVec a, show w541791.ex ℚ_[l] g * w209888.w693447 (l := l) ι = w209888.w693447 (l := l) ι * g from w541791.w999026 e, ← mulVec_mulVec]⟩))
  have off : ∀ b, ε *ᵥ b = b → ∀ v, ε *ᵥ v = 0 → ad D.L _ b *ᵥ v = 0 := fun b u v z => by rw [← u, w741582 w942649, z, mulVec_zero]
  have pa : ∀ g ∈ w611110 l (S.C D₀) k' y, w541791.ex _ g ∈ adjoin ℚ_[l] (ad D.L ℚ_[l] '' ↑(wt D.L h 0 ⊓ w831843 D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i)) :=
    fun g u => by
      obtain ⟨a, p, q⟩ := w598620 w553964 n1 (w960100 (w475049.trans w303567) u)
      refine Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ ?_)) (w541791.w010327 q)
      have z : ε *ᵥ (w246276 _ ι *ᵥ a - ε *ᵥ w246276 _ ι *ᵥ a) = 0 := by rw [mulVec_sub, mulVec_mulVec _ ε ε, pl.1.1, sub_self]
      rw [← add_sub_cancel (ε *ᵥ w246276 _ ι *ᵥ a) (w246276 _ ι *ᵥ a)]
      exact add_mem (w344057 a (lie_mem' (w960100 w219224 u) p)) (Submodule.mem_sup_left ⟨w369883.2 (off _ (fs h (.inl rfl)).1 _ z),
        w842896.2 fun b m => LT.A.K.w820623 (off _ (fs b (.inr m)).1 _ z) ▸ zero_mem _⟩)
  obtain ⟨lam, cl, w952561, e, e0, w281353, wl⟩ := w900963 w236842 w293067 w079641 w597550 (by omega) w871141 w941228
  obtain ⟨c₁, sg⟩ := sig w537118 w597550 ⟨w871141, pl, ul D l M Fact.out w894543 w871141⟩ (by omega) w222759 cl w281353 (fun v z => ⟨by
    simpa using wl 0 v (w369883.2 (off _ (fs h (.inl rfl)).1 v z)), off _ (fs Z (.inr w617143)).1 v z⟩) w209388
  obtain ⟨C₁, w747348⟩ := w219048 _ D.L l h Z 𝔰 _ lam e e0 w941228 wl ⟨Units.isUnit _, hT.1⟩ (fun a u => (fs a u).2) w617143 w209388
  obtain ⟨C₂, w583709⟩ := w219048 _ D.L l h Z 𝔰 _ lam e e0 w941228 wl ⟨Units.isUnit _, (inv_mem hT).1⟩ (fun a u =>
    (congrArg _ (fs a u).2).symm.trans (by rw [mulVec_mulVec, Units.inv_mul, one_mulVec])) w617143 w209388
  obtain ⟨s₀, hs⟩ := pow_unbounded_of_one_lt (max C₁ C₂) (w695490.v596482 (l := l))
  obtain ⟨r, w228715, w111935⟩ := v498322 l w236842 w597550
  obtain ⟨d₀, c₄, cn⟩ := w361913 _ D.L l 𝔥 _ ⟨_, D.mem⟩ ⟨Units.isUnit _, hT.1⟩ w817884 w389923 w669414 r w228715
  obtain ⟨c₀, rr, z, w503105⟩ := w187560 D₀ st.w996675.2.1 D.n
  obtain ⟨⟨w₀, em, -⟩, -⟩ := w503105 D ι (Y + 3) 3 w942729 le_rfl (w145016 w910061 (by omega) (by omega)) three_pos dvd_rfl (by omega)
  obtain ⟨C, w046811⟩ := w981709 w085426 ul em (d * l ^ s₀) c' w024830.1.1 b' w707706 (w160964.1 hT.2 _ c')
  obtain ⟨J, w585370⟩ : ∃ J, J = c₁ * (6 * c + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨m, m0', hn⟩ := v952775 (Fact.out : l.Prime).one_lt (c₄ * c₄ * C + 1) (15 + J * l + ⌈X₀⌉₊ + (Y + 1)) (c + 1)
  obtain ⟨α₀, a0, A, A1, A2, w800264⟩ := sg ((6 * c + 1) * m) _ (pow_pos (w575353 (l := l)) m) w951036
  obtain ⟨⟨s₁, s1, s1'⟩, s₂, s2, s2'⟩ := cn m
  have w555825 : c₁ * ((6 * c + 1) * m + 1) ≤ J * m ∧ m ≤ J * m := by
    have := Nat.mul_le_mul_left c₁ m0'
    constructor <;> nlinarith [Nat.zero_le (c₁ * c * m)]
  have w959722 : 15 + J * m * l + ⌈X₀⌉₊ + (Y + 1) ≤ (15 + J * l + ⌈X₀⌉₊ + (Y + 1)) * m := by
    nlinarith [Nat.mul_le_mul_left ⌈X₀⌉₊ m0', Nat.mul_le_mul_left Y m0']
  generalize (15 + J * l + ⌈X₀⌉₊ + (Y + 1)) * m = X at hn w959722
  generalize J * m = j at w555825 w959722
  have w234606 : Real.log ((15 * l ^ j : ℕ) : ℝ) ≤ X := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    refine (add_le_add (Real.log_le_self (by positivity)) (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity))
      (by positivity))).trans ?_
    exact_mod_cast (by omega : 15 + j * l ≤ X)
  have w732350 : ∀ β ∈ A, w962158 (l ^ j) β := fun β u => w680760 (A2 β u).2.1 (pow_dvd_pow l w555825.1) (v023688 j)
  have p1 : 0 < 15 * l ^ j := Nat.mul_pos (by decide) (v023688 j)
  refine ⟨X, (Nat.le_ceil X₀).trans (Nat.cast_le.2 (by omega)), w915440 m 𝔥, 15 * l ^ m, j, A.image (· * ι), _, s₂.card * C, α₀, a0,
    ⟨w942729, le_rfl, w857985 w555825.2, by exact_mod_cast (by omega : 2 ≤ X), w234606, le_trans ?_ w234606, ι, Y + 1, w145016 w910061 (by omega) (by omega),
      Nat.cast_le.2 (by omega), fun α u => ?_⟩, w857985 le_rfl, mul_dvd_mul_left 15 (pow_dvd_pow l w555825.2), w225675 m0 (fun g u => ?_)
      (Nat.mul_pos (by decide) (v023688 m)) (Dvd.dvd.mul_right (by decide) _) (dvd_mul_left _ _), w046811 m s₂ _ s2' ?_, ?_, ?_, fun s α u v q =>
        let ⟨γ, g, β, b, e⟩ := w800264 s α u v q; ⟨γ, g, _, Finset.mem_image_of_mem _ b, by rw [e, Matrix.mul_assoc]⟩⟩
  · have := (Finset.card_image_le (f := (· * ι))).trans (A1.trans (Nat.pow_le_pow_right (by omega) w555825.1))
    exact Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 (Finset.insert_nonempty _ _)))
      (Nat.cast_le.2 ((Finset.card_insert_le _ _).trans (by omega)))
  · obtain ⟨β, w747348, w583709, rfl⟩ : ∃ β ∈ w265173 D l M, w962158 (l ^ j) β ∧ α = β * ι := (Finset.mem_insert.1 u).elim (fun e => ⟨_, w573008 w695490.v023688
      (one_mem _), w680760 (w842341 1) (one_dvd _) (v023688 j), e.trans ((congrArg (· * ι) w533388).trans (Matrix.one_mul ι)).symm⟩) fun u =>
        let ⟨β, b, e⟩ := Finset.mem_image.1 u; ⟨β, (A2 β b).1, w732350 β b, e.symm⟩
    exact w543100 w541791 (w145016 w910061 le_rfl Y.le_succ) w395834 w747348.1 (w573261 β w747348) (w680760 w583709 (dvd_mul_left _ _) p1)
  · obtain ⟨g, u', rfl⟩ := w492736 w338389 w317680 w748634 w541791 hι (st.w996675.2.2.1 ▸ st.w996675.1.1) (w445133 w761905 w219224 w514551.2.1) u
    exact w374330 g u'
  · rintro _ ⟨_, w026888, γ₀, w586492, u, u₀, ⟨σ, f, mu⟩, ⟨σ₀, f₀, w858191⟩, cg, rfl⟩
    obtain ⟨β, ub, rfl⟩ := Finset.mem_image.1 w026888
    obtain ⟨w887293, -, s, κ, w582664, w525533, w607539, w017321⟩ := A2 β ub
    have w271599 := w732350 β ub
    obtain ⟨b, rfl⟩ := (isUnit_iff_isUnit_det β).2 w271599.2.1.isUnit
    have w685206 := (st.w265582 (3 * j)).1
    obtain ⟨γ', w674276, w780643, w459993⟩ := w709383 l ul w541791 hι (mul_mem w586492 w685206)
    obtain ⟨g, tg⟩ := w412079 (l := l) mu
    obtain ⟨g₀, w420614⟩ := w412079 (l := l) w858191
    have w894435 : g ∈ w611110 l (S.C D₀) k' y := ⟨u, ⟨σ, f, mu⟩, tg⟩
    have w196862 : g₀ ∈ w611110 l (S.C D₀) k' _ := ⟨u₀, ⟨σ₀, f₀, w858191⟩, w420614⟩
    obtain ⟨g, w835748, rfl⟩ := w728113 (w098861 w894435) (w329786 w317680 w894435)
    obtain ⟨g₀, w378722, rfl⟩ := w728113 (w098861 w196862) (w329786 w317680 w196862)
    have m768693 : g⁻¹.1 ∈ w611110 l (S.C D₀) k' y := let ⟨_, a, b⟩ := w881235 w894435; Units.inv_eq_of_mul_eq_one_left b ▸ a
    have mv := w618898 w685206 w273546.1 w196862
    rw [← w991834, ← w991834, map_inv, ← Units.val_mul, ← Units.val_mul] at mv
    have kl : ∀ γ ∈ D₀.w499190 3, w511522 l γ ∈ w216463 l D₀.L ⊓ w276613 l D₀.L := fun γ u =>
      ⟨w324636 u, w085313 (w451526 (g := w608183.w858857 γ) (w573008 two_pos u).1 (w396008 ul u))⟩
    have w269440 : l ^ (3 * j) ∣ (15 * l ^ j) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm j]; exact dvd_mul_left _ _
    have p0 : 0 ≤ ‖(l : ℚ_[l])‖ ^ (3 * j) := by positivity
    have w547345 := v576702 (γ := w511522 l γ₀) w835748.1 w378722.1 (kl _ w685206).1 kw.1 (w881442 (w881442 (by
      rw [w991834, w392289, ← sub_mul]
      exact (w962180 (nz γ₀.1) _).trans ((w968726 p0).2 (w266240 mu tg (pow_pos p1 3) w269440 w608540))) ((w968726 p0).2 (w577697.1 (w825642 w269440 cg))))
        ((norm_sub_rev _ _).trans_le ((w968726 p0).2 (w266240 w858191 w420614 (pow_pos p1 3) w269440 w608540))))
      (by rw [w991834]; exact (w968726 p0).2 ((w770763 st).w305471 (w085030 (fun j => (st.w265582 j).2.1) _)))
    have w392221 := mul_mem (inv_mem (kl _ w685206)) (mul_mem w378722 (kl _ w685206))
    generalize (w511522 l (w (3 * j)))⁻¹ * (g₀ * w511522 l (w (3 * j))) = v₀ at mv w547345 w392221
    have w492569 := inv_mem w835748
    have w111806 := mul_mem (mul_mem (kl _ w586492) (kl _ w685206)) (inv_mem (mul_mem (mul_mem w492569 kw) w392221))
    rw [← w991834, map_mul, ← inv_mul_cancel_right (w511522 l γ₀ * _) (g⁻¹ * W * v₀)] at w459993
    generalize w511522 l γ₀ * w511522 l (w (3 * j)) * (g⁻¹ * W * v₀)⁻¹ = w366876 at w547345 w111806 w459993
    obtain ⟨ν, w450665, w948310⟩ := w039984 w541791 w111806
    obtain ⟨g', g1, g2⟩ := w039984 w541791 w492569
    obtain ⟨v', -, v2⟩ := w039984 w541791 w392221
    rw [Units.val_mul, w541791.w354129 w111806.2.2 (mul_mem (mul_mem w492569 kw) w392221).2.2, Units.val_mul, w541791.w354129 (mul_mem w492569 kw).2.2 w392221.2.2,
      Units.val_mul, w541791.w354129 w492569.2.2 kw.2.2, w638097, ← w948310, ← g2, ← v2, ← mul_assoc, ← mul_assoc] at w459993
    have w934057 : ∀ x ∈ ({g'.1, g'.1⁻¹} : Set _), x ∈ adjoin ℚ_[l] (ad D.L ℚ_[l] '' ↑(wt D.L h 0 ⊓ w831843 D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i)) := by
      rintro _ (rfl | rfl)
      · exact g2 ▸ pa _ m768693
      · rw [g2, inv_eq_right_inv (w541791.w426225 w492569.2.2 g.inv_mul)]
        exact pa _ w894435
    have w855738 : w039537 (b.1 * ι) (v089970 γ₀ (v089970 (w (3 * j)) x)) = w039537 (b * w608183.w858857 γ').1 (w039537 ι x) := by
      rw [← v286093.w963817, ← w009614, ← w528135, ← w528135, Matrix.mul_assoc, ← w780643, ← Matrix.mul_assoc, Units.val_mul]
    refine ⟨w528135 b.1 ι _ ▸ w887293.1.2 _ (hι.2 _ (w893910 w586492 (w893910 w685206 w273546.1))), _, w046201 c' w024830.1.1 b' w707706 (w451526 w887293.1 (w573261 _ w887293)) w020806 w674276 t0 w271599
      ((w695490.w039603 w887293).1 w271599) dt m0' w555825.2 w525533 w607539 (ext_iff_mulVec.2 fun v => by
        rw [← mulVec_mulVec, w017321 _ (by rw [mulVec_mulVec, w802353, zero_mulVec]), mulVec_mulVec]) (Units.ext w459993) w450665.2 (by
          rw [w948310, ← w541791.w908886, ← map_sub]; exact (w541791.w419407 _).trans w547345) g1.2 ⟨g1.1, w526161 (g2 ▸ w374330 _ m768693)⟩
      (Units.ext (show Commute v'.1 (v734540 t.1) from v2 ▸ w985132 w553964 t1 w541791 w273546 w130284 ht.1 w785716 w570428 (w960100 w303567 mv))) ?_, ?_⟩
    · rintro _ (rfl | rfl)
      · exact (w968726 (by positivity)).2 fun i i' => (w747348 _ (w924134.1 g1.1) w934057 _ s w582664 i i').trans ((le_max_left _ _).trans hs.le)
      · exact (w968726 (by positivity)).2 fun i i' => (w583709 _ (w924134.1 g1.1) w934057 _ s w582664 i i').trans ((le_max_right _ _).trans hs.le)
    · rw [w855738, ← w528135, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, w528135, ← w528135 t.1]
      exact congrArg _ ((w934931 (W := LinearMap.eqLocus (w343542 (t.1 * ι)).mulVecLin (w343542 ι).mulVecLin)).2 (fun b u => (w506176 _ b).trans
        ((congrArg w729349 ((mulVec_mulVec _ _ _).symm.trans (w785716 b u))).trans (w506176 _ b).symm)) w273546.2.2)
  · have q : c₄ * c₄ * C * X ^ c < l ^ m := (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (by omega) c.le_succ)).trans_lt hn
    have : c₄ * (s₂.card * C * X ^ c) < c₄ * (w915440 m 𝔥).relIndex (D.w499190 3) :=
      calc c₄ * (s₂.card * C * X ^ c) ≤ c₄ * (c₄ * l ^ (m * d₀) * C * X ^ c) := by gcongr
        _ = c₄ * c₄ * C * X ^ c * l ^ (m * d₀) := by ring
        _ < l ^ m * l ^ (m * d₀) := Nat.mul_lt_mul_of_pos_right q (v023688 _)
        _ = l ^ (m * (d₀ + 1)) := by ring
        _ ≤ _ := s1.trans (Nat.mul_le_mul_left _ (w111935 𝔥 m s₁ s1'))
    exact_mod_cast Nat.lt_of_mul_lt_mul_left this
  · have q : X < l ^ m := ((Nat.le_self_pow c.succ_ne_zero X).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans_lt hn
    have q' : 15 * l ^ m + X + 2 ≤ l ^ (m + 5) := by
      have := Nat.mul_le_mul_left (l ^ m) (Nat.pow_le_pow_left w585468 5)
      rw [pow_add]
      omega
    have : (15 * l ^ m + X + 2) ^ c < l ^ ((6 * c + 1) * m) := (Nat.pow_le_pow_left q' c).trans_lt (by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right w585468 (by nlinarith [Nat.mul_le_mul_left c m0']))
    exact_mod_cast this
end w581521.E7
