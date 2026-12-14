import P.M40208

noncomputable section
namespace w439130.w165290
open Classical w439130.w469703 w439130.w057554 w439130.w559789

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {u θ η : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : w280684 D B T} {m : Fin 4} {t : Γ}
local notation "ι" => algebraMap K F
variable (C E u θ η t) in
structure w752523 : Prop extends w102596 u C where
  dt : w063846 E u θ η
  sc : ∃ c : K, c ≠ 0 ∧ E = c • D
  w421570 : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e
  bs : ∀ m, u m ∈ B ∧ w902096 E (v324100 m u) ∈ B
  w130284 : ∀ i, (∃ c, θ i = ι c) ∧ ∃ c, η i = ι c
  tm : ∀ e m, ∀ x ∈ w344057 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e), ∀ y ∈ w344057 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e), x / y ∈ w193074 C e
  two : ∀ x, (C.S x).w579066 2 = t
  w316179 : ∀ x i j, i ≠ j → (C.S x).w579066 (θ i - θ j) = 1
  pp : ∀ x i j, (C.S x).w579066 (u i) = n746359 (C.S x).w579066 u → (C.S x).w579066 (u j) = n746359 (C.S x).w579066 u →
    (C.S x).w579066 (w603763 E u θ i j) ≤ (C.S x).w579066 2
  hs : ∀ x i j, ∃ (s : F) (k : K), ∀ d, s * s = θ i - θ j ∧ 2 * s * (C.S x).δ d s = η i - η j + 2 * ι k ∧
    ι k ∈ (C.S x).w579066.valuationSubring
  hH : ∀ x, w265173 u (C.S x).w579066 → ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
    (C.S x).w579066 (v489398 E ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < 1
variable (C E u θ η m) in
structure w895075 (e : w927134 C) (v : Valuation F Γ) (z : F) (n : ℕ) : Prop where
  pl : w877358 K v
  ht : w875373 (v z) = 1
  reg : w799124 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e) v.valuationSubring
  hd : ∀ g, v (v231836 C e g) ≤ v g
  hm : w875373 (v (v387176 (v324100 m u) 0)) = n
  or : n = 0 ∨ 7 ≤ n
  tm : ∀ g ∈ w193074 C e, w875373 (W C e g) = w875373 (v g) ∧ (W C e g ≤ 1 → v g ≤ 1)
  ok : v364617 u m v
  ord : v121985 v u m = n
namespace w752523
variable (h : w752523 E u θ η C t)
include h
theorem w165933 (e : w927134 C) (m : Fin 4) {x : F} (hx : x ∈ w344057 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e)) : x ∈ w193074 C e := by
  simpa using h.tm e m x hx 1 (by simp [w344057])
theorem v337716 {σ : Type} [SetLike σ F] {O : σ} (a : ∀ c, ι c ∈ O) (m i : Fin 4) : v324100 m θ i ∈ O ∧ v324100 m η i ∈ O := by
  obtain ⟨⟨c, e⟩, c', e'⟩ := h.w130284 (v324100 m id i)
  rw [w875444 θ, w875444 η, e, e']
  exact ⟨a c, a c'⟩
theorem w644468 {e : w927134 C} (a : v364617 u m (W C e)) {v : Valuation F Γ} (b : w222322 (C.S e.1) (C.q e.1 e.2) (w193074 C e) e.2 v) :
    ∃ z n, w895075 E u θ η C m e v z n := by
  obtain ⟨w747348, ⟨z, w583709⟩, w462446, w810668, w623347⟩ := b
  have ok : v364617 u m v := fun i hi => w008118 h.ne (fun i j => (w623347 _ (h.w022064 e i j)).2) (a i hi)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((w714754 w747348).1 (ok.w586492 h.ne).1)
  have o : v121985 v u m = n := by
    rw [← hn, w559789.v121985, ← ok _ (w216423 (i := 3) (by decide)), ← w752792 (h.ne _) (h.ne _), ok.v387176, w262950, map_div₀,
      ok _ (w216423 (i := 3) (by decide))]
  obtain ⟨c, -, hc⟩ := h.sc
  refine ⟨z, n, w747348, w583709, ⟨h.dt.v324100 m, fun g hg => ?_, fun g hg => (w810668 g).1.trans hg,
    fun i hi => ⟨(ok.v321794 h.ne hi).le, w786551 (ok.v321794 h.ne hi)⟩, h.v337716 (w558340 w747348) m, by simpa using w522294 w747348 7⟩,
    fun g => (w810668 g).1, hn, ?_, w623347, ok, o⟩
  · rw [hc]; exact w846310 w747348 w462446 c g hg
  · have := h.w421570 v w747348 ⟨z, w583709⟩ m
    rw [o] at this
    omega
theorem fin {e : w927134 C} (a : v364617 u m (W C e)) {f : F} (hf : f ∈ w193074 C e)
    (hR : ∀ R : Subalgebra K F, w799124 E (v324100 m u) (v324100 m θ) (v324100 m η) (v231836 C e) R → v387176 (v324100 m u) 0 ∈ R ∧ (v387176 (v324100 m u) 0)⁻¹ ∈ R → (w902096 E (v324100 m u))⁻¹ ∈ R → f ∈ R)
    (w573381 : ∀ v z n, w895075 E u θ η C m e v z n → v f ≤ 1) : (∃ e', C.Edge e e') ∨ 0 ≤ w875373 (W C e f) := by
  refine (C.kinds e.1 e.2).imp_right fun b => ?_
  rcases b with ⟨R, r1, r2⟩ | ⟨v, b⟩
  · have g : ∀ i, v387176 (v324100 m u) i ∈ R ∧ (v387176 (v324100 m u) i)⁻¹ ∈ R := fun i => by
      rw [v387176, inv_div, div_neg, div_eq_mul_inv, div_eq_mul_inv, w875444 u m i, w875444 u m 3]
      exact ⟨mul_mem (neg_mem (r1 _ (h.bs _).1).1) (r1 _ (h.bs _).1).2,
        neg_mem (mul_mem (r1 _ (h.bs _).1).1 (r1 _ (h.bs _).1).2)⟩
    obtain ⟨c, -, hc⟩ := h.sc
    refine (r2 f (hR R ⟨h.dt.v324100 m, fun g hg => ?_, fun g hg => (r2 g hg).2.1, fun i _ => g i,
      h.v337716 R.algebraMap_mem m, ?_⟩ (g 0) (r1 _ (h.bs m).2).2)).2.2.2
    · rw [hc, Derivation.smul_apply]; exact R.smul_mem (r2 g hg).1 c
    · have := R.algebraMap_mem (7 : K)⁻¹
      rwa [map_inv₀, map_ofNat] at this
  · obtain ⟨z, n, c⟩ := h.w644468 a b
    rw [(c.tm f hf).1]; exact (w714754 c.pl).1 (w573381 v z n c)
theorem w504903 (x : C.V) (n : ℕ) : (C.S x).w579066 (2 ^ n) = t ^ n := by rw [map_pow, h.two]
theorem tod (n : ℕ) : w875373 (t ^ n) = 0 := by rw [← h.w504903 C.root, (C.S _).w342915]
theorem v379739 : t < 1 := (h.two C.root).symm.trans_lt w208215.w652699
theorem w731930 (e : w927134 C) : W C e 2 = t := by
  have := w044847 _ e.2 2
  rwa [map_ofNat, h.two] at this
theorem w794211 {x : C.V} (a : v364617 u m (C.S x).w579066) {i : Fin 4} (hi : i ≠ 0) : (C.S x).w579066 (w603763 E (v324100 m u) (v324100 m θ) i 3) ≤ (C.S x).w579066 2 := by
  rw [w729922]; exact h.pp x _ _ (a _ (w216423 hi)) (a _ (w216423 (by decide)))
theorem w226963 {x : C.V} (a : v364617 u m (C.S x).w579066) {y : F} (e : (C.S x).w579066 (v387176 (v324100 m u) 0) = (C.S x).w579066 (y ^ 28))
    (b : (C.S x).w579066 (y ^ 4 * v413562 E (v324100 m u)) ≤ (C.S x).w579066 2) : w300491 E (v324100 m u) (v324100 m θ) (v324100 m η) (C.S x).w579066 y :=
  ⟨h.dt.v324100 m, w208215.w652699, (pow_le_one_iff_of_nonneg (a := (C.S x).w579066 y) zero_le' (by norm_num : 28 ≠ 0)).1
    (((map_pow _ _ _).symm.trans e.symm).trans_le (a.w586492 h.ne).1), e, a.v321794 h.ne (by decide), a.v321794 h.ne (by decide),
    fun i j c => by rw [w875444 θ m i, w875444 θ m j]; exact h.w316179 x _ _ (w950455 m i j c), h.w794211 a (by decide),
    h.w794211 a (by decide), b⟩
theorem w023841 {x : C.V} (a : w265173 u (C.S x).w579066) (m : Fin 4) : w300491 E (v324100 m u) (v324100 m θ) (v324100 m η) (C.S x).w579066 1 :=
  h.w226963 (a.v014755 m) (by rw [a.w586492 h.ne, one_pow, map_one]) (by
    have b : (C.S x).w579066 (w603763 E (v324100 m u) (v324100 m θ) 0 3) ≤ (C.S x).w579066 2 := by rw [w729922]; exact h.pp x _ _ (a _) (a _)
    exact (congrArg (C.S x).w579066 (by linear_combination -(h.dt.v324100 m).w061671)).trans_le ((C.S x).w579066.map_add_le
      ((C.S x).w579066.map_sub_le b (h.w794211 (a.v014755 m) (i := 1) (by decide))) (h.w794211 (a.v014755 m) (i := 2) (by decide))))
theorem v546566 (e : w927134 C) {i j : Fin 4} (c : i ≠ j) (a : (C.S e.1).w579066 (w603763 E (v324100 m u) (v324100 m θ) i j) ≤ (C.S e.1).w579066 2) :
    W C e (w215611 E (v324100 m u) i j) = 1 := by
  have b := h.w316179 e.1 _ _ (w950455 m i j c)
  obtain ⟨⟨c1, e1⟩, -⟩ := h.w130284 (v324100 m id i)
  obtain ⟨⟨c2, e2⟩, -⟩ := h.w130284 (v324100 m id j)
  rw [w603763, w875444 θ m i, w875444 θ m j] at a
  rw [e1, e2, ← map_sub] at a b
  exact (w305471 _ e.2 ((a.trans_lt w208215.w652699).trans_eq b.symm)).trans ((w044847 _ _ _).trans b)
variable [CharZero F]
theorem v356603 : 0 < t := (w893465 (C.S C.root).w579066 two_ne_zero).trans_eq (h.two _)
theorem v749107 [IsAlgClosed K] {x : C.V} (a : v364617 u m (C.S x).w579066) : ∃ y, w300491 E (v324100 m u) (v324100 m θ) (v324100 m η) (C.S x).w579066 y := by
  rcases w102596.w055606 a with b | b
  · exact ⟨1, h.w023841 b m⟩
  obtain ⟨d⟩ := h.tow102596.v680926 x
  have k := w692547 _ d (h.tod 7) ((h.tow102596.w258930 m).le (fun _ => v387176 (v324100 m u) 0 * v413562 E (v324100 m u) ^ 7) (pow_pos h.v356603 7).ne' (h.tod 7)
    (fun e => h.w165933 e m (by simp [w344057])) (fun _ _ _ _ _ => w118672) (fun e c _ => by
      have c' := h.tow102596.v482476 c
      rw [map_mul, c'.w586492 h.ne, one_mul, map_pow, ← h.two e.1]
      exact pow_le_pow_left' (by simpa using (h.w023841 c' m).w605533) 7)
    (fun e c => h.fin (h.w597550 e m c) (h.w165933 e m (by simp [w344057])) (fun R r g _ => (r.v456095 g).1) fun v z n c => by
      have := w055674 c.pl c.ht c.reg.w544493 (c.reg.tow063846.w586492 0) c.hm (one_mem _)
        (sub_mem (c.reg.all 2 (by decide)).1 (c.reg.all 1 (by decide)).1) c.or
      rw [c.reg.tow063846.w330596] at this
      exact (congrArg v (by rw [v413562]; ring)).trans_le this) ⟨x, d⟩ (b.w807418 d))
  obtain ⟨c, hc⟩ := (C.S x).scale (v387176 (v324100 m u) 0)
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 28)
  rw [map_pow] at hc
  refine ⟨_, h.w226963 a hc (le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) zero_le' ?_)⟩
  rw [map_mul, hc, ← map_mul] at k
  rw [h.two, ← map_pow]
  exact (congrArg (C.S x).w579066 (by ring)).trans_le k
omit h in
theorem w080596 {e : w927134 C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : w895075 E u θ η C m e v z n) (hu : ∀ i, u i ≠ 0) :
    v (w174216 (v324100 m u) * w065886 E (v324100 m u) (v324100 m θ) ^ 4) ≤ 1 ∧ (n ≠ 0 → v (w174216 (v324100 m u) * w065886 E (v324100 m u) (v324100 m θ) ^ 4) = 1 → n = 8) := by
  obtain ⟨b, w747348, b', w583709, e1⟩ := c.reg.v930430
  have := lead (X := w065886 E (v324100 m u) (v324100 m θ)) c.pl c.ht c.reg.w544493 (c.reg.tow063846.w586492 0) c.hm (c.reg.all 1 (by decide)).1 w747348 w583709
    (by rwa [c.reg.tow063846.w330596]) c.or
  rw [map_mul, w174216, map_div₀, map_mul, map_pow, c.ok.v321794 hu (i := 1) (by decide), c.ok.v321794 hu (i := 2) (by decide), mul_one,
    one_pow, div_one, ← map_mul]
  exact ⟨this.1, this.2.1⟩
theorem w868735 {e : w927134 C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : w895075 E u θ η C m e v z n) (a : w265173 u (W C e)) :
    v387176 (v324100 m u) 0 ∈ v.valuationSubring ∧ (v387176 (v324100 m u) 0)⁻¹ ∈ v.valuationSubring :=
  have b := w265173.w586492 (w := v) (fun i => w008118 h.ne (fun i j => (c.tm _ (h.w022064 e i j)).2) (a i)) h.ne m
  ⟨b.le, w786551 b⟩
theorem w789401 : ((∀ e m, w943200 u m (W C e) → W C e (w174216 (v324100 m u) * w065886 E (v324100 m u) (v324100 m θ) ^ 4) ≤ t ^ 12) ∧
    ∀ x m, v364617 u m (C.S x).w579066 → (C.S x).w579066 (w174216 (v324100 m u) * w065886 E (v324100 m u) (v324100 m θ) ^ 4) ≤ t ^ 12) ∨
    ∀ e m, w943200 u m (W C e) → ∀ v z n, w895075 E u θ η C m e v z n → n = 0 ∨ n = 8 := by
  refine (h.tow102596.w189907 (fun m => w174216 (v324100 m u) * w065886 E (v324100 m u) (v324100 m θ) ^ 4) (w174216 (v324100 0 u) * w101007 E (v324100 0 u) ^ 4) (pow_pos h.v356603 12).ne' (h.tod 12)
    (fun e m => ⟨h.w165933 e m (by simp [w344057]), h.w165933 e 0 (by simp [w344057])⟩) (fun x m a b => ?_)
    (fun e m c => h.fin (h.w597550 e m c) (h.w165933 e m (by simp [w344057])) (fun R r g _ => (r.v456095 g).2.2.1)
      fun v z n c => (w080596 c h.ne).1)
    fun e c => h.fin (c.v014755 0) (h.w165933 e 0 (by simp [w344057])) (fun R r g _ => (r.v456095 g).2.1)
      fun v z n k => (k.reg.v456095 (h.w868735 k c)).2.1).imp_right fun a e m b v z n c => ?_
  · have p := h.w023841 a m
    obtain ⟨s, hs, w410163⟩ := w377413 p.v918797
    have := p.w550863; have := w786551 p.g2
    have : w215611 E (v324100 m u) 1 3 ∈ (C.S x).w579066.valuationSubring := p.v799560.le
    have : v387176 (v324100 m u) 0 ∈ (C.S x).w579066.valuationSubring := (a.w586492 h.ne m).le
    have : v387176 (v324100 m u) 1 ∈ (C.S x).w579066.valuationSubring := p.g1.le
    rw [one_pow, one_mul] at w410163
    have k : (C.S x).w579066 (w174216 (v324100 m u) * (w065886 E (v324100 m u) (v324100 m θ) - w101007 E (v324100 m u)) ^ 4) ≤ t ^ 12 := (w741303
      (r := v387176 (v324100 m u) 0 * v387176 (v324100 m u) 1 * (v387176 (v324100 m u) 2)⁻¹ ^ 3 * (3 * 7⁻¹ * w215611 E (v324100 m u) 1 3 * s ^ 2) ^ 4) (by vr)
      (by rw [w065886, w410163, w174216]; ring)).trans_eq (h.w504903 x 12)
    rw [h.dt.w161139 0, ← h.dt.w161139 m] at b ⊢
    refine w748425 _ (k.trans_lt (b.elim (fun c => c.trans_eq ((C.S x).w579066.map_eq_of_sub_lt (w748425 _ ?_)).symm) id))
    exact ((congrArg (C.S x).w579066 (by ring)).trans_le k).trans_lt c
  · exact (Classical.em _).imp_right fun n0 => (w080596 c h.ne).2 n0
      (w827733 c.pl (a e m b).1 ((c.tm _ (h.w165933 e m (by simp [w344057]))).1.symm.trans (a e m b).2))
end w752523

end w439130.w165290
