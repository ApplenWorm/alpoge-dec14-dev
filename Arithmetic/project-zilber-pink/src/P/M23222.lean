import P.M50219
import P.M82318
import P.M26085
import P.M83225
import P.M32929

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.S
open Matrix Complex Filter Topology MvPolynomial
open w964983 (v930430)
open w964983.P (E w902096 w171605 w667821 w611667 w893910 w350410)
variable {D : w063846} (K : w151962 D) {x y : w295602 D.n ℝ} {f : w585939 D} {k m r : ℕ} {S : Set (w295602 D.n ℝ)} {s : ℂ}

theorem w908218 : D.v132842 D.y₀ = K.B.map star * K.A.map star ∧ K.A.map star * K.B.map star = 1 := by
  refine ⟨Eq.trans ?_ ((congrArg (·.map (starRingEnd ℂ)) K.w085426.2.symm).trans Matrix.map_mul),
    (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans
      ((congrArg (·.map (starRingEnd ℂ)) K.w085426.1).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
  rw [w063846.v132842, w063846.pm, N.w019269.w307075, show (ad D.L ℝ D.y₀).map ofReal ^ 2 = (ad D.L ℝ D.y₀ ^ 2).map ofReal from
    (map_pow ofRealHom.mapMatrix _ 2).symm]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, map_mul,
    map_sub, conj_I, conj_ofReal, map_inv₀, map_ofNat]
  ring
def w915899 (S : Set (w295602 D.n ℝ)) : Set (ℂ × (Fin K.N → ℂ)) := {0}ᶜ ×ˢ (K.cd '' S)
theorem w889667 : v522024 D D.X := fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem w791361 (h : v522024 D S) (hx : x ∈ S) (s0 : s ≠ 0) : w915899 K S ∈ 𝓝 (s, K.cd x) := prod_mem_nhds (isOpen_ne.mem_nhds s0)
  ((((Ab.w538269 K.tow122178 (h x hx).1).eventually (h x hx).2).and (K.op.1.eventually_mem (K.bij.2 x (h x hx).1).1)).mono
    fun v a => ⟨_, a.1, (K.bij.1 v a.2).2⟩)
def v407895 (L : Matrix (Fin K.N) (Fin D.n) ℂ) (q : ℂ × (Fin K.N → ℂ)) : ℂ := q.1⁻¹ * (L * K.v795964 q).det
def w718370 (Q : w704041 D.n r) (k m : ℕ) (σ : ℂ →+* ℂ) (h : w427199 D.n ℂ) (θ : w295602 D.n ℝ → Fin r → ℂ) (G : w295602 D.n ℝ → w427199 D.n ℂ)
    (ω : Matrix (Fin K.N) (Fin D.n) ℂ → ℂ) (q : ℂ × (Fin K.N → ℂ)) : Prop :=
  w911996 Q D.L.c (K.B.map star) k σ (fun i => K.hat k (θ · i) q) (of fun i j => K.hat (k * m) (G · i j) q)
    (fun l i => w269440 K.V (0, h *ᵥ Pi.single l 1) (K.hat k (θ · i)) q)
    (fun l i j => w269440 K.V (0, h *ᵥ Pi.single l 1) (K.hat (k * m) (G · i j)) q) ω
theorem w128547 (w393737 : w950512) (z : w295602 D.n ℂ) : K.w614456 k z f y = ∑ l, z l * K.w614456 k (Pi.single l 1) f y :=
  (congrArg ((fderiv ℂ (K.hat k f) (1, K.cd y)).toLinearMap ∘ₗ ((w393737 D K).2.1 (1, K.cd y)).1.mk' ∘ₗ LinearMap.inr ℂ ℂ _)
    (pi_eq_sum_univ' z)).trans (by simp only [map_sum, map_smul]; rfl)

section
variable (hy : y ∈ D.X)
include hy
theorem w553587 : K.hat k f (s, K.cd y) = s ^ k * f y := congrArg (s ^ k * f ·) (K.bij.2 y hy).2.1
theorem w753946 (G : w295602 D.n ℝ → w427199 D.n ℂ) : (of fun i j => K.hat k (G · i j) (s, K.cd y)) = s ^ k • G y :=
  Matrix.ext fun i j => w553587 K (f := (G · i j)) hy
theorem w210809 : K.v795964 (s, K.cd y) = E D y * K.B.map star := congrArg (D.e2 · * K.B.map star) (K.bij.2 y hy).2.2
theorem w151830 (h : w608761 D f y) : AnalyticAt ℂ (K.hat k f) (s, K.cd y) :=
  (analyticAt_fst.pow k).mul (((Ab.w821142 K.tow122178 hy).1 h).comp_of_eq analyticAt_snd rfl)
theorem w870435 (w393737 : w950512) (h : w608761 D f y) (z : ℂ × w295602 D.n ℂ) :
    w269440 K.V z (K.hat k f) (s, K.cd y) = s ^ k * (k * z.1 * f y + K.w614456 k z.2 f y) :=
  (((((w393737 D K).2.2.2.2 y hy).2 s).2 k f).2 h z).self_of_nhds.trans (w553587 K hy)
theorem v363833 (w393737 : w950512) (h : w608761 D f y) (g : w427199 D.n ℂ) :
    w269440 K.V (1, g *ᵥ 0) (K.hat k f) (s, K.cd y) = k * K.hat k f (s, K.cd y) := by
  rw [w870435 K hy w393737 h, w553587 K hy, w128547 K w393737]
  simp [mul_left_comm]
theorem w690796 (cn : w964983.w731612) (it : w291498) (w393737 : w950512) (w040329 : w650551) {γ : w473129 D.n} (a : w323984 D.L D.y₀ γ) {ι : Type} [Fintype ι]
    {u : ι → w585939 D} {c : ι → ℂ} (hf : f ∈ D.w414667) (hu : ∀ i, u i ∈ D.w414667)
    (e : ∀ x ∈ D.X, f (v089970 γ x) = D.w825404 (v930430 D γ) x ^ k * ∑ i, c i * u i x) (G : w427199 D.n ℂ) (b : Fin D.n) :
    ∑ l, (D.w825404 (v930430 D γ) y ^ m • (v930430 D γ * G)) l b * K.w614456 k (Pi.single l 1) f (v089970 γ y) =
      D.w825404 (v930430 D γ) y ^ (m + k) * ∑ i, c i * ∑ l, G l b * K.w614456 k (Pi.single l 1) (u i) y := by
  have t := fun x hx => w040329 D K _ (w611667 a).1 x hx _ ((w611667 a).2.2 x hx)
  have n := fun x hx => pow_ne_zero k (w964983.P.w733844 (y := x) cn a hx).1
  have q : K.w614456 k (G · b) (w367446 D (v930430 D γ) k f) y = ∑ i, c i * K.w614456 k (G · b) (u i) y :=
    w264436 (fun i => w151830 K hy ((it D _).1.1 (hu i).1 y hy)) (Eventually.mono (w791361 K w889667 hy one_ne_zero) (by
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
      simp only [w553587 K hx, w367446, (t x hx).1, e x hx, mul_div_cancel_left₀ _ (n x hx), Finset.mul_sum _ _ (s ^ k),
        mul_left_comm (s ^ k)])) _
  rw [((t y hy).2.2.2 k f ((it D _).1.1 hf.1 _ (w893910 a hy))).2, w367446, (t y hy).1, div_eq_iff (n y hy), w128547 K w393737] at q
  simp only [w128547 K w393737 (G · b)] at q
  rw [pow_add, mul_assoc, mul_comm (_ ^ k), ← q, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
variable (ch : N.w722121) (w109143 : N.w781405)
include ch w109143
theorem v795964 : D.v132842 y * (E D y * K.B.map star) = E D y * K.B.map star ∧
    E D y * K.B.map star * (K.A.map star * D.v132842 y) = D.v132842 y ∧ K.A.map star * (E D y * K.B.map star) = 1 := by
  obtain ⟨p, q⟩ := w908218 K
  have b : D.v132842 D.y₀ * K.B.map star = K.B.map star := by rw [p, Matrix.mul_assoc, q, Matrix.mul_one]
  have a : K.A.map star * D.v132842 D.y₀ = K.A.map star := by rw [p, ← Matrix.mul_assoc, q, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [← b, ← Matrix.mul_assoc (E D y), ← Matrix.mul_assoc, (w171605 ch w109143 hy).a]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K.B.map star), ← p, w964983.P.w837989 ch w109143 hy,
      mul_nonsing_inv_cancel_left _ _ (w171605 ch w109143 hy).u]
  · rw [← a, Matrix.mul_assoc, ← Matrix.mul_assoc (D.v132842 _), (w667821 ch w109143 hy).2.2, b, q]
theorem w676138 {G : w427199 D.n ℂ} (h : (1 - D.v132842 y) * G * D.v132842 D.y₀ = 0) :
    G * K.B.map star = E D y * K.B.map star * (K.A.map star * G * K.B.map star) := by
  have e := congrArg (· * K.B.map star) h
  simp only [(w908218 K).1, Matrix.mul_assoc, (w908218 K).2, Matrix.mul_one, Matrix.zero_mul, Matrix.sub_mul, Matrix.one_mul,
    sub_eq_zero] at e
  rw [Matrix.mul_assoc (K.A.map star), e, ← Matrix.mul_assoc (K.A.map star), ← Matrix.mul_assoc (E D y * _), (v795964 K hy ch w109143).2.1]
end

theorem v956908 (ch : N.w722121) (w109143 : N.w781405) (cn : w964983.w731612) (lv : F.w249175) (w603763 : w964983.w658972) (it : w291498) (w393737 : w950512) (w040329 : w650551) : w777587 := by
  intro D K k r θ bs
  have ia := fun γ h => (((lv D 3).1 γ).1 h).1
  have d1 : ∀ γ ∈ D.w499190 3, (v930430 D γ).det = 1 := fun γ h => w756253 γ (((lv D 3).1 γ).1 h).2
  have w357546 := fun j (f : w585939 D) (a : f ∈ w902096 D) (b : ∀ γ ∈ D.w499190 3, ∀ y ∈ D.X, f (v089970 γ y) = D.w825404 (v930430 D γ) y ^ (k * j) * f y) =>
    bs.2.2.2.2 j f ⟨a, b⟩
  have h1 := fun m G (h : v514832 D (k * m) G) => w357546 (m * D.n) _ (w605494 h.1).1 fun γ a y b => by
    simp only [(h.2 y b).2 γ a, det_smul, det_mul, d1 γ a, one_mul, Fintype.card_fin, ← pow_mul, mul_assoc]
  have w293545 := (w393737 D K).2.2.2.1
  refine ⟨?_, fun m G h => ?_⟩
  · choose P _ hP using fun a : {a : ℕ × (w295602 D.n ℝ → w427199 D.n ℂ) // v514832 D (k * a.1) a.2} => h1 _ _ a.2
    obtain ⟨T, t1, t2⟩ := v738330 P
    refine ⟨_, t1.image Subtype.val, fun _ ⟨a, _, e⟩ => e ▸ a.2, fun y hy => ?_⟩
    obtain ⟨m, hm⟩ := eventually_atTop.1 (w603763 D 3 three_pos dvd_rfl y hy)
    obtain ⟨G, g1, g2, w731638⟩ := hm (k * m) (Nat.le_mul_of_pos_left m bs.2.1)
    obtain ⟨a, u, v⟩ := t2 (θ y) ⟨(m, G), g1, w731638⟩ ((hP _ y hy).symm.trans_ne g2)
    exact ⟨a, ⟨a, u, rfl⟩, (hP a y hy).trans_ne v⟩
  have w911673 := fun j w (F : w295602 D.n ℝ → w427199 D.n ℂ) (e : k * j = k * m * (D.n - 1) + w) (a : ∀ i j, (F · i j) ∈ w902096 D)
      (b : ∀ y ∈ D.X, ∀ γ ∈ D.w499190 3, F (v089970 γ y) = D.w825404 (v930430 D γ) y ^ w • (v930430 D γ * F y)) i l =>
    w357546 j (fun y => ((G y).adjugate * F y) i l) (w496204 ((w605494 h.1).2 i) fun p => a p l) fun γ u y v => by
      simp only [(h.2 y v).2 γ u, b y v γ u, adjugate_smul, adjugate_mul_distrib, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc (G y).adjugate, ← Matrix.mul_assoc (v930430 D γ).adjugate, adjugate_mul, d1 γ u, one_smul,
        Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin, e]
      ring
  refine ⟨h1 m G h, w357546 _ _ (pow_mem (w605494 (F := fun y => K.A.map star * G y * K.B.map star) fun i j => w496204
    (fun l => w496204 (fun _ => (w902096 D).algebraMap_mem _) fun p => h.1 p l) fun _ => (w902096 D).algebraMap_mem _).1 k)
    fun γ u y v => ?_, fun a => ⟨fun i => w357546 _ _ (w496204 (fun l => h.1 l a) fun l => w293545 _ _ _ (bs.2.2.1 i).1) fun γ u y v => ?_,
      fun i j => ?_⟩⟩
  · have e : K.A.map star * (v930430 D γ * G y) * K.B.map star =
        K.A.map star * v930430 D γ * E D y * K.B.map star * (K.A.map star * G y * K.B.map star) := by
      simpa only [Matrix.mul_assoc] using congrArg (K.A.map star * v930430 D γ * ·) (w676138 K v ch w109143 (h.2 y v).1)
    show (K.A.map star * G (v089970 γ y) * K.B.map star).det ^ k = _ * (K.A.map star * G y * K.B.map star).det ^ k
    rw [(h.2 y v).2 γ u, Matrix.mul_smul, Matrix.smul_mul, det_smul, e, det_mul, ← ((w393737 D K).2.2.2.2 y v).1, Fintype.card_fin]
    ring
  · simp only [(h.2 y v).2 γ u]
    simpa only [Finset.univ_unique, Finset.sum_singleton, one_mul, Nat.mul_succ] using w690796 K v cn it w393737 w040329 (ia γ u)
      (u := fun _ : Unit => (θ · i)) (c := fun _ => 1) (bs.2.2.1 i).1 (fun _ => (bs.2.2.1 i).1) (fun x hx => by
        rw [Fintype.sum_unique, one_mul]
        exact (bs.2.2.1 i).2 γ u x hx) (G y) a
  have e : k * (m * (D.n + 1)) = k * m * (D.n - 1) + (k * m + k * m) := by
    rw [show D.n + 1 = D.n - 1 + 2 by have := a.pos; omega]
    ring
  refine ⟨w911673 _ _ _ e (fun i j => w496204 (fun l => h.1 l a) fun l => w293545 _ _ _ (h.1 i j)) (fun y v γ u => Matrix.ext fun i j => ?_) i j,
    ?_, fun m' G' h' => w911673 _ _ G' (by ring) h'.1 (fun y v => (h'.2 y v).2) i j⟩
  · simp only [(h.2 y v).2 γ u]
    exact w690796 K v cn it w393737 w040329 (ia γ u) (h.1 i j) (fun p => h.1 p j)
      (fun x hx => congrFun (congrFun ((h.2 x hx).2 γ u) i) j) (G y) a
  · simp only [Matrix.mul_assoc]
    refine w911673 _ _ (fun y => ad D.L ℂ (G y · a) * G y) e (N.w019269.w508730.mul (N.w019269.w863079.ad fun l => h.1 l a) h.1) (fun y v γ u => ?_) i j
    simp only [(h.2 y v).2 γ u]
    refine (congrArg (· * _) (L.w758509 _ (v930430 D γ *ᵥ (G y · a)))).trans ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, ← Matrix.mul_assoc, (w611667 (ia γ u)).1.2]

variable {θ : w295602 D.n ℝ → Fin r → ℂ} {G : w295602 D.n ℝ → w427199 D.n ℂ}
theorem w333840 (ch : N.w722121) (w109143 : N.w781405) (it : w291498) (w393737 : w950512) (w419095 : w777587) (bs : w053045 3 k θ) (h : v514832 D (k * m) G) :
    (∀ x ∈ D.X, (∀ i, w608761 D (θ · i) x) ∧ ∀ a b, w608761 D (G · a b) x) ∧
      ∃ Q : w704041 D.n r, ∀ q ∈ w915899 K D.X, w718370 K Q k m (.id ℂ) 1 θ G (v407895 K · q) q := by
  have h0 := fun x hx => And.intro (fun i => (it D _).1.1 (bs.2.2.1 i).1.1 x hx) fun a b => (it D _).1.1 (h.1 a b).1 x hx
  obtain ⟨⟨w047994, a1, w747348⟩, ⟨w260135, a2, w583709⟩, c⟩ := (w419095 D K k r θ bs).2 m G h
  choose w645496 a3 w462446 using fun a => (c a).1
  choose w239012 w560602 w810668 using fun a i j => ((c a).2 i j).1
  choose w210908 w531508 w623347 using fun a i j => ((c a).2 i j).2.1
  refine ⟨h0, ⟨w047994, w260135, w645496, w239012, w210908⟩, ?_⟩
  rintro ⟨s, _⟩ ⟨s0, y, hy, rfl⟩
  simp only [w718370, v407895, w553587 K hy, w210809 K hy, w870435 K hy w393737 ((h0 y hy).1 _), w870435 K hy w393737 ((h0 y hy).2 _ _), one_mulVec,
    mul_zero, zero_mul, zero_add]
  refine w911996.smul (Q := ⟨w047994, w260135, w645496, w239012, w210908⟩) (t := θ y) (g := G y) (dt := fun l i => K.w614456 k (Pi.single l 1) (θ · i) y)
    (dg := fun l i j => K.w614456 (k * m) (Pi.single l 1) (G · i j) y) (ω := fun L => (L * (E D y * K.B.map star)).det)
    ⟨w747348 y hy, fun L => ?_, (w462446 · · y hy), (w810668 · · · y hy), (w623347 · · · y hy)⟩ a1 a2 a3 w560602 w531508 s0
  show (L * G y * K.B.map star).det ^ k = eval (θ y) w260135 * (L * (E D y * K.B.map star)).det ^ k
  rw [← w583709 y hy, Matrix.mul_assoc L, w676138 K hy ch w109143 (h.2 y hy).1, ← Matrix.mul_assoc L, det_mul, mul_pow, mul_comm]

abbrev v761038 (k m : ℕ) (θ : w295602 D.n ℝ → Fin r → ℂ) (G : w295602 D.n ℝ → w427199 D.n ℂ) (w : w427199 D.n ℂ) :=
  w002935 (fun i => K.hat k (θ · i)) (fun i j => K.hat (k * m) (G · i j)) w⁻¹
theorem v500975 (w393737 : w950512) (Q : w704041 D.n r) (k m : ℕ) : ∃ R : ℂ × w295602 D.n ℂ → _ → MvPolynomial (Fin r ⊕ (Fin D.n × Fin D.n) ⊕ Unit) ℂ,
    ∀ (σ : ℂ →+* ℂ) h θ G S (w : w427199 D.n ℂ), w.det = 1 → v522024 D S →
      (∀ x ∈ S, (∀ i, w608761 D (θ · i) x) ∧ ∀ a b, w608761 D (G · a b) x) → (∀ q ∈ w915899 K S, ∃ ω, w718370 K Q k m σ h θ G ω q) →
      ∀ s ≠ 0, ∀ x ∈ S, (G x).det ≠ 0 → ∀ j, AnalyticAt ℂ (v761038 K k m θ G w j) (s, K.cd x) ∧ ∀ z : ℂ × w295602 D.n ℂ,
        w269440 K.V (σ z.1, (h * w) *ᵥ (σ ∘ z.2)) (v761038 K k m θ G w j) =ᶠ[𝓝 (s, K.cd x)]
          fun q => eval₂ σ (v761038 K k m θ G w · q) (R z j) := by
  refine (v038025 (E := ℂ × (Fin K.N → ℂ)) Q D.L.c (K.B.map star) k (k * m)).imp fun R hR σ h θ G S w w247127 op ho w537118 s s0 x hx d => ?_
  have hX := (op x hx).1
  simp only [← mulVec_mulVec]
  refine hR σ _ (fun z => K.V (z.1, h *ᵥ z.2)) _ _ w w247127
    (fun q => (((w393737 D K).2.1 q).1.mk' ∘ₗ LinearMap.prodMap .id h.mulVecLin).isLinear) (fun i => w151830 K hX ((ho x hx).1 i))
    (fun i j => w151830 K hX ((ho x hx).2 i j)) ((congrArg det (w753946 K hX G)).trans_ne ((det_smul _ _).trans_ne
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d))) (Eventually.mono (w791361 K op hx s0) fun q hq => ⟨w537118 q hq, ?_⟩)
  obtain ⟨s, _⟩ := q
  obtain ⟨-, x, hx, rfl⟩ := hq
  exact ⟨fun i => v363833 K (op x hx).1 w393737 ((ho x hx).1 i) h, fun i j => v363833 K (op x hx).1 w393737 ((ho x hx).2 i j) h⟩
theorem w397363 (z : ℂ × w295602 D.n ℂ) : (RingHom.id ℂ z.1, (1 * 1 : w427199 D.n ℂ) *ᵥ (RingHom.id ℂ ∘ z.2)) = z :=
  Prod.ext rfl (by rw [mul_one, one_mulVec]; rfl)

end w581521.w240050.S
