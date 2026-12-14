import P.M93160
import P.M86607
import P.M79009
import P.M94339
import P.M24898
import P.M25258
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w579530
open Matrix w380013 w380013.K w380013.A w380013.w559729 w063846 MvPolynomial
open Lie (v298013)
open Ideal (mem_span_singleton)
def w633398 : Prop := w786381 (w185926 := (w399838.Y.v836415 28)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e _ => ∀ N, ∃ s : Finset (w397618 e), ↑s ⊆ v885827 p e.H e.μ e.w836620 N ∧ w725118 e (4 * N + 1) fun {L _ U _} I =>
  ∀ a' ∈ e.𝒜 L, ∀ κ (z : U.S →+* e.W) x' Γ, w754265 N a' κ (z.comp I.x) x' Γ → ∃ n ∈ s, ∃ g, IsUnit g ∧ Γ = g * n * I.e.map z
theorem w357095 (w : w460388) (w646542 : w560377) (w292559 : w181655) (fb : w010274) (cn : w500482) (w733344 : w720344) (lt : w890962) (w022064 : w526299) : w633398 := w581521.w380013.w786381.up ( w400162 (w575629 w646542) <| w400162 w292559 <|
    w400162 (w575629 (w901604 fb)) <| w400162 (w575629 (w901604 cn)) <| w400162 (w575629 w733344) <| w400162 (w575629 lt) <| w400162 w022064 <|
    w844077 fun D C p _ e _ h3 _ ⟨E₀, w022064⟩ _ lt _ w733344 _ cn _ fb _ w292559 _ w646542 N => by
  obtain ⟨s, w361029, s2⟩ := (w733344 N).2
  refine ⟨s, w361029, fun M c a m U φ I l _ a' m' κ z x' Γ ⟨α, y, o, t⟩ => ?_⟩
  obtain ⟨-, w857491, -, w811440, -⟩ := w.2 p e.toLoc
  have ok := ((w292559 _ a m).2 _ l).1
  obtain ⟨⟨u, -⟩, -, -, G, w723107, g2⟩ := I.fr
  obtain ⟨v, v1, v2, v3⟩ := I.ok.2.2
  obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, -, hν, w694113, ⟨a1, a2, a3⟩, w747348, -⟩ := w328107 w022064 c m m' o t
  obtain rfl : z.comp I.x = x₀ := RingHom.ext fun f => w671525 _ (DFunLike.congr_fun e1 f)
  obtain rfl : Γ = ε'⁻¹ * (r * w225860 p e.H e.μ N ν e.W * ε) := Matrix.map_injective (w671525 e.toLoc) w694113
  obtain ⟨⟨Z, q, -⟩, -⟩ := fb _ _ _ ok e.W e.w836620 (z.comp I.x) w857491 w811440
  have k := (((cn _ _ _ ok e.W rfl e.w836620 U (w788783 w _) w811440).2 _ I).2 _ _ z Z w857491 w811440 q).1 (w466390 a1.1 a2 (w885129 _) (a3 _ ⟨_, l, q⟩))
  have ae := w179757 (v599770 u) z
  have ar := v599770 (w646542.1 r (Submonoid.mem_sup_left hr.1))
  have wn : w102026 p e.H e.μ ⊤ (w237790 p e.H e.μ e.W) := ⟨1, w835229, (mul_one _).symm⟩
  have hσ := hr.2
  obtain ⟨r, rfl⟩ := w300525 hr.1
  have cm : w697109 e.w836620 (w237790 p e.H e.μ e.W * ex e.H 0 * v.map z) (w237790 p e.H e.μ e.W)
      (diagonal r * (diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) * (ε * (I.e.map z)⁻¹)) := by
    have := w051461 (w832757 ae.1.1 (w957214 g2 k)) (a3 _ ⟨_, l, w529939 w723107 k⟩)
    rw [v3, Matrix.map_mul, w449680] at this
    rw [w161820.w287139, mul_one]
    refine w051461 this ?_
    rw [w697109, Matrix.map_mul, hσ, diagonal_map (map_zero _), diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [map_pow, map_natCast]
    exact commute_diagonal _ _
  obtain ⟨x, x1, g, w838305, w862646⟩ : ∃ x ∈ v885827 p e.H e.μ e.w836620 N, ∃ g, v298013 e.H.L g ∧ w684781 e.w836620 (w237790 p e.H e.μ e.W * ex e.H 0 * v.map z)
      (diagonal r * (diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) * (ε * (I.e.map z)⁻¹)) N = g * x := lt e.W (.id _) e.w836620 N 0 (v.map z) _ _ ⟨w857491, (w788783 w _).2.2.1, w811440, rfl, w748126⟩ (fun _ h => absurd rfl h) (w179757 v1 z)
    (fun i j => mem_span_singleton.2 (by
      rw [← Matrix.map_one z (map_zero z) (map_one z), ← Matrix.map_sub _ (map_sub z)]; exact w754871 z (mem_span_singleton.1 (v2 i j))))
    (w685102 (w725154 e.tow681938) w857491.1 wn (w885129 _)) ⟨⟨⟨_, v599770 (w179757 v1 z).1, by rw [w161820.w287139, mul_one]⟩, wn⟩,
      w175277 ar (w690356 hν) (w939312 (v599770 a1) (w860305 ae)), cm⟩
  have it : ∀ N, w072818 e.w836620 (w237790 p e.H e.μ e.W) N = w237790 p e.H e.μ e.W ^ N := fun N => by
    induction N with
    | zero => rfl
    | succ N ih => rw [w522480, w449680, ih, pow_succ']
  have w396367 : w237790 p e.H e.μ e.W ^ N * (diagonal r * diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) =
      diagonal r * w225860 p e.H e.μ N ν e.W := by
    rw [w237790, w225860, diagonal_pow, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i
    rw [Pi.pow_apply, mul_left_comm, ← pow_mul, ← pow_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 2
    have h1 := abs_le.1 (hν i)
    have h2 := abs_le.1 (w725154 e.tow681938 i)
    obtain h | h | h : e.H.wt i ⬝ᵥ e.μ = -1 ∨ e.H.wt i ⬝ᵥ e.μ = 0 ∨ e.H.wt i ⬝ᵥ e.μ = 1 := by omega
    all_goals rw [h]; norm_num; omega
  rw [w684781, ← w755115 cm, it, ← mul_assoc, w396367] at w862646
  obtain ⟨n, ⟨n1, g', w570428, rfl⟩, -⟩ := s2 x x1
  refine ⟨n, n1, ε'⁻¹ * (g * g'), (w860305 (v599770 w747348)).1.1.mul (w838305.1.mul w570428), ?_⟩
  rw [← nonsing_inv_mul_cancel_right _ ε (w433939 ae), ← mul_assoc _ _ (I.e.map z), w862646]
  simp only [mul_assoc])
theorem w404665 (w : w460388) (f670928 : w015664) (cl : w214240) (w910061 : w748115) (w410163 : w258687) (un : w494866) (nb : w976151) (w022064 : w526299) (w603763 : w334143) (w357546 : w153586) (sp : w704743) (w510753 : w604362)
    (pr : w746596) (w087246 : w551205) (w105579 : w633398) : w685350 := w581521.w380013.w786381.up ( w400162 nb <| w400162 w022064 <| w400162 w603763 <| w400162 w357546 <| w400162 sp <| w400162 w510753 <| w400162 pr <| w400162 w087246 <| w400162 w105579 <|
    w844077 fun D _ p _ e _ h3 _ w105579 _ w087246 _ pr _ w510753 _ sp _ w357546 _ w603763 _ ⟨E₀, w022064⟩ _ nb N M c a m U φ I l w535036 a' m' κ w753216 O _ χ z x' Γ o h => by
  have w788783 := w788783 w e.toLoc
  obtain ⟨s, s1, s2⟩ := w105579 N
  haveI := o.2.1.isPrime
  choose b κ' V π y g sh Q using fun n : s => (w510753 N M c a m U φ I l w535036 n (s1 n.2) ((w584435 p O).comap z) (Ideal.comap_isPrime _ _))
    (w581521.w568236.v011502 z (Ideal.mem_span_singleton_self _))
  obtain ⟨T, _, ψ, i, w036286, w573381⟩ := w692223 w788783 w410163 un o z V π (fun n => ⟨(sh n).2.2.1, Q n⟩) .univ
  choose v w573381 using fun n => w573381 n (Finset.mem_univ n)
  by_contra ne
  have hT := ((w603763 _ N a m a' m' κ O _ _ x' Γ).2 h).1 T i
  have P0 : ∀ n b κ' V π y g, w681938 N b κ' I n V π y g → ∀ t ∈ V.w380327, ∀ ξ u, IsUnit u → w754265 N a' κ (t.comp (π.comp I.x)) ξ
      (u * n * I.e.map (t.comp π)) → ∃ r, (g * n.map V.j * I.e.map π).map t = r * (u * n * I.e.map (t.comp π)) ∧
        w760293 e 0 a' b (κ' * κ⁻¹) (.id _) ξ (t.comp y) r := fun n b κ' V π y g k t t0 ξ u u0 q => by
    have : (g * n.map V.j * I.e.map π).map t = g.map t * u⁻¹ * (u * n * I.e.map (t.comp π)) := by
      rw [Matrix.map_mul, Matrix.map_mul, show (n.map V.j).map t = n from Matrix.ext fun _ _ => DFunLike.congr_fun t0 _, mul_assoc u,
        mul_assoc _ u⁻¹, nonsing_inv_mul_cancel_left _ _ (w141970 u0), mul_assoc]
      rfl
    exact ⟨_, this, w087246 M c a m a' m' b k.1 N κ w753216 κ' k.2.1 V _ y _ k.2.2.2.2 t t0 ξ _ _
      ((k.2.2.2.1.1.map t.mapMatrix).mul (isUnit_nonsing_inv_iff.2 u0)) this q⟩
  obtain ⟨g₀, hg⟩ := w055653 e.ι (w671525 _) e.ι.range.subtype fun r => r.2
  have w047994 : ∀ (b : w873598 e (3 * M)) (j : e.W →+* T) ξ, w682678 e b j ξ ↔ w933418.w584380 b (j.comp g₀) ξ := fun b j ξ => exists₃_congr fun x y E =>
    and_congr_right fun _ => forall₂_congr fun r _ => ⟨fun ⟨u, k, k'⟩ => ⟨⟨_, u, rfl⟩, k, k'.trans
      (congrArg j (w671525 _ (DFunLike.congr_fun hg ⟨_, u, rfl⟩)).symm)⟩, fun ⟨u, k, k'⟩ => ⟨g₀ u, (DFunLike.congr_fun hg u).trans k, k'⟩⟩
  have W : ∀ n : s, ∃ (V : w110935 e) (π : _) (v : V.S →+* T) (d : ℕ) (F : ℕ → MvPolynomial (a'.R ⊕ Fin e.s.N × Fin e.s.N) V.S), w954675 U V π ∧
      v.comp π = i.comp z ∧ ∀ k, (F k).eval₂ v (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2) ∣ (p : T) ^ d ∧ ∀ t ∈ V.w380327, ∀ ξ u, IsUnit u →
        w754265 N a' κ (t.comp (π.comp I.x)) ξ (u * n.1 * I.e.map (t.comp π)) →
          (p : e.W) ^ k ∣ (F k).eval₂ t (Sum.elim ξ fun r => (u * n.1 * I.e.map (t.comp π)) r.1 r.2) := fun n => by
    obtain ⟨w841755, mk', hm, w412269, fa⟩ := id (sh n)
    obtain ⟨i₁, f₁, c₁, -⟩ := e.w369873.fn _ a' m'
    obtain ⟨i₂, f₂, c₂, -⟩ := e.w369873.fn _ _ w841755
    by_cases m768693 : ∀ r r', (v n).comp (y n) (f₂ r) * i.comp x' (f₁ r') = (v n).comp (y n) (f₂ r') * i.comp x' (f₁ r)
    swap
    · obtain ⟨r, m768693⟩ := not_forall.1 m768693
      obtain ⟨r', m768693⟩ := not_forall.1 m768693
      obtain ⟨d, hd⟩ := w861245 w036286.1 w036286.2.1 (sub_ne_zero.2 m768693)
      refine ⟨V n, π n, v n, d, fun _ => C (y n (f₂ r)) * X (.inl (f₁ r')) - C (y n (f₂ r')) * X (.inl (f₁ r)), hm, w573381 n, fun k =>
        ⟨by simpa using hd, fun t t0 ξ u u0 q => ?_⟩⟩
      obtain ⟨_, -, q⟩ := P0 _ _ _ _ _ _ _ (sh n) t t0 ξ u u0 q
      have := (sp M c a' m' _ _ w788783.2.1 _ (w459576 mk' (w520097 h3 w753216))).1 _ w841755 _ _ _ _ _ _ _ q c₁ c₂ r' r
      simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, Sum.elim_inl, mul_comm (t _)]
      exact sub_eq_zero.2 this ▸ dvd_zero _
    have w331580 := w357546 M c a m _ w841755 N _ _ _ _ _ fa
    have w403562 : i.comp (z.comp U.j) = (v n).comp (V n).j := by rw [← hm.w403562, w573381 n]; rfl
    haveI := w036286.2.1
    obtain ⟨γ, hγ, c', w871141, η, η', G, G', ζ, w802905, w538570, w179563, w413218, w225275⟩ := e.w369873.w325576 M c _ w841755 a' m' i₂ f₂ i₁ f₁ c₂ c₁ T _ _ _ _ w036286.1.2 inferInstance
      (fun c' w871141 x _ _ r _ k => ((nb M c c' w871141).1 r k).1 x) ((w047994 _ _ _).1 (pr M c a m _ w841755 N _ T _ _ _ _ w036286.1 w036286.2.1
        (((w603763 _ N a m _ w841755 _ _ _ _ _ _).2 w331580.1).1 T (v n)))) ((w047994 _ _ _).1 (w403562 ▸ pr M c a m a' m' N κ T _ _ _ _ w036286.1 w036286.2.1 hT)) m768693
    obtain ⟨V', π', ζ', v', r1, r2, rfl, -, fa'⟩ := w331580.2.2.2.2.2.2 a' m' c' w871141 γ hγ η G η' G' w802905 w538570 T (v n) ζ w036286.1.2 w179563
    have w066881 := w459576 (w558873 h3 (w859955 hγ)) mk'
    have w029510 : w681938 N a' _ I n V' (π'.comp (π n)) (ζ'.comp η') ((G' * G⁻¹).1.map ζ' * (g n).map π') := ⟨m', w066881, hm.comp r1, (w939312 (w179757 (by
      rw [Units.val_mul, coe_units_inv]; exact w939312 (v599770 (w218499 w538570).1) (w860305 (v599770 (w218499 w802905).1))) _) (w179757 (v599770 w412269) _)).1, by
      rw [Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc] at fa'
      rw [← r1.1]; exact fa'⟩
    replace r2 : v'.comp (π'.comp (π n)) = i.comp z := by rw [← w573381 n, ← r2]; rfl
    generalize (G' * G⁻¹).1.map ζ' * (g n).map π' = g' at w029510
    obtain ⟨k, u, u', e1, e2⟩ := (sp M c a' m' _ (.id _) w788783.2.1 _ (w459576 w066881 (w520097 h3 w753216))).2
    obtain ⟨Z, w617143, w020316⟩ : ∃ Z : MvPolynomial (a'.R ⊕ Fin e.s.N × Fin e.s.N) V'.S,
        Z.eval₂ v' (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2) ≠ 0 ∧ (w929197 (3 * M) (w342685 p (w430843 γ) * κ' n * κ⁻¹) 1 → ∀ (t : V'.S →+* e.W) ξ,
          Z.eval₂ t (Sum.elim ξ fun r => (g' * n.1.map V'.j * I.e.map (π'.comp (π n))).map t r.1 r.2) = 0) := by
      by_cases cg : w929197 (3 * M) (w342685 p (w430843 γ) * κ' n * κ⁻¹) 1
      · replace cg := w003214 (fun _ => w367226 w753216) cg
        rw [mul_assoc, w994853 h3 w753216.1, mul_one, one_mul] at cg
        obtain ⟨r, q⟩ := not_forall.1 fun q => ne ⟨T, _, ψ, i, n, s1 n.2, V', v', _, _, g', w036286,
          ⟨m', w753216, w029510.2.2.1, w029510.2.2.2.1, w029510.2.2.2.2.v694194 cg⟩, r2, w413218, Matrix.ext q⟩
        obtain ⟨r', q⟩ := not_forall.1 q
        exact ⟨C ((g' * n.1.map V'.j * I.e.map (π'.comp (π n))) r r') - X (.inr (r, r')), by simpa [sub_eq_zero] using q,
          fun _ _ _ => by simp⟩
      · exact ⟨1, fun q => w036286.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (by rw [eval₂_one] at q; rw [q]; exact zero_mem _)),
          fun q => absurd q cg⟩
    obtain ⟨d, hd⟩ := w861245 w036286.1 w036286.2.1 w617143
    refine ⟨V', _, v', d, fun j => (∑ r, X (.inl (u r)) * C (ζ' (η' (u' r)))) ^ j * Z, w029510.2.2.1, r2, fun j => ⟨?_, fun t t0 ξ u u0 q => ?_⟩⟩ <;>
      simp only [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_C, eval₂_X, Sum.elim_inl]
    · exact ((w324479 w036286.1.2 isUnit_one (by rw [← w413218]; simpa using w669836 ((v'.comp ζ').comp η') e1)).pow j).mul_left_dvd.2 hd
    · obtain ⟨r, w087246, w105579⟩ := P0 _ _ _ _ _ _ _ w029510 t t0 ξ u u0 q
      refine by_contra fun nd => ?_
      obtain ⟨-, rfl, cg⟩ := e2 _ _ _ w105579 (w113031 w788783.2.1 w788783.2.2.1 fun k => nd ((pow_dvd_pow_of_dvd k j).mul_right _)) inferInstance
      rw [← one_mul (u * _ * _), ← w087246, w020316 cg, mul_zero] at nd
      exact nd (dvd_zero _)
  choose V π v d F w247127 w187560 w850106 using W
  obtain ⟨V', τ, ρ, t1, t2, w823203⟩ := w514506 w788783 w910061 w410163 V π w247127 .univ
  obtain ⟨t, w748634, w874698⟩ := w823203 T _ v w036286.1.2 w187560
  have := w240283 w788783 f670928 cl a.w368920 (w249472 w m) (x := τ.comp I.x) (w535036.pull t1).1 t w036286.1 w036286.2.1 (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2)
    (fun ξ o => ∃ w005195 Γ', w754265 N a' κ ξ w005195 Γ' ∧ o = Sum.elim w005195 fun r => Γ' r.1 r.2) (∑ n, d n + 1) (fun f k => by
      rw [← t1.w403562, ← RingHom.comp_assoc, w748634]
      exact w021432 w022064 c m m' hT _ f fun ξ w005195 Γ' q => k _ _ ⟨w005195, Γ', q, rfl⟩)
    (∏ n, MvPolynomial.map (ρ n (Finset.mem_univ n)) (F n (∑ n, d n + 1))) (by
      rintro r w575353 _ ⟨ξ, Γ', q, rfl⟩
      obtain ⟨n, n1, u, u0, rfl⟩ := s2 M c a m U φ I l w535036 a' m' κ (r.comp τ) ξ Γ' q
      rw [eval₂_prod]
      refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨n, n1⟩))
      rw [← t2 ⟨n, n1⟩ (Finset.mem_univ _)] at q t1 ⊢
      rw [eval₂_map]
      exact (w850106 ⟨n, n1⟩ _).2 _ (((w247127 _).w403562 _).symm.trans ((t1.w403562 r).trans w575353)) ξ u u0 q)
  simp only [eval₂_prod, eval₂_map, w874698] at this
  obtain ⟨r, hr⟩ := this.trans ((Finset.prod_dvd_prod_of_dvd _ _ fun n _ => (w850106 n _).1).trans (Finset.prod_pow_eq_pow_sum _ _ _).dvd)
  exact w036286.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ⟨r, (w036286.1.1.pow _).1
    ((mul_one _).trans (hr.trans (by rw [pow_succ, mul_assoc])))⟩)))
theorem w985073 (w : w460388) (rel : w476069.w537828) (f670928 : w015664) (cl : w214240) (w910061 : w748115) (e1 : w842124) (w410163 : w258687) (un : w494866) (fb : w010274) (w292559 : w181655) (w603763 : w334143)
    (cn : w500482) (w733344 : w720344) (lt : w890962) (nb : w976151) (w022064 : w526299) (w357546 : w153586) (on : w918227) (sp : w704743) (w510753 : w604362) : w685350 :=
  w404665 w f670928 cl w910061 w410163 un nb w022064 w603763 w357546 sp w510753 (w029043 w f670928 cl w910061 e1 nb w022064) (w361029 w357546 on) (w357095 w (w123828 w rel) w292559 fb cn w733344 lt w022064)
end w581521.w556393.w579530
