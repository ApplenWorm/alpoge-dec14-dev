import P.M20186
import P.M21339
import P.M32929
import P.M48218

set_option autoImplicit false
noncomputable section
namespace w581521.w964983.P
open Matrix Complex Filter Topology w174642.B w174642.w942788
open w581521.N (v298013 w165337 w722121 w781405)
open w581521.Lie (w725101 w264051 w846000 w876214)
variable {D : w063846} {x y : w295602 D.n ℝ}

theorem w442278 : Continuous (ad D.L ℂ) := (w447472 D.L ℂ).continuous_of_finiteDimensional
theorem w697890 : Continuous D.e2 := (continuous_const.add w442278).add ((w442278.pow 2).const_smul (2 : ℂ)⁻¹)
theorem w836294 {n : ℕ} : Continuous (v337716 (n := n)) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
theorem w623947 : Continuous D.v132842 :=
  ((((w442278.comp w836294).const_smul I).add ((w442278.comp w836294).pow 2)).const_smul (2 : ℂ)⁻¹).neg
theorem w381088 : Continuous (v201174 D) :=
  continuous_const.matrix_mul (continuous_id.matrix_conjTranspose.matrix_mul continuous_const)
theorem w016528 (P : w427199 D.n ℂ) : Continuous (v879687 P) :=
  ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add continuous_const

theorem size {ι : Type} {g : ι → w427199 D.n ℂ} {y : ι → w295602 D.n ℝ} (c : w686899 g) (m : ∀ i, w737117 (D.v132842 x) (D.v132842 (y i)) (g i)) :
    ∃ C, ∀ i, ‖y i‖ * ‖(v879687 (D.v132842 x) (v201174 D (g i) * g i)).det‖ ≤ C := by
  have w593578 := c.map (continuous_id'.matrix_mul (((w016528 (D.v132842 x)).comp' (w381088.matrix_mul
    continuous_id')).matrix_adjugate.matrix_mul (continuous_const.matrix_mul w381088))) fun i => (m i).v179057 (m i).v201174
  have c1 := w686899.w752677 (w447472 D.L ℝ) ((injective_iff_map_eq_zero _).2 fun _ => w128633 D.mem)
    (f := fun i => ‖(v879687 (D.v132842 x) (v201174 D (g i) * g i)).det‖ • y i) (w686899.v361912 fun p => w686899.v361912 fun q => by
      obtain ⟨C, e⟩ := (w593578.map (φ := fun M => 2 * ‖M p q‖)
        (continuous_const.mul (continuous_id.matrix_elem p q).norm) fun _ => rfl).le
      refine w686899.v376669 fun i => le_trans ?_ (e i)
      rw [map_smul, Matrix.smul_apply, Matrix.smul_apply, norm_smul, norm_smul, norm_norm, mul_left_comm, w577540 (y i), w307075]
      exact mul_le_mul_of_nonneg_left (w262899 _ p q) (norm_nonneg _))
  exact (c1.map continuous_norm fun i => by rw [norm_smul, norm_norm, mul_comm]).le

theorem w463929 (hc : w725101) (co : w264051) : w686899 fun y : D.X => D.co D.y₀ y := by
  obtain ⟨b, -, o, -⟩ := hc _ D.L _ D.mem
  refine ⟨_, o.isCompact_closure.image (f := Lie.w596062 D.L D.y₀) (w836294.add ((w836294.comp
    (continuous_const.matrix_mulVec continuous_id)).const_smul I)), fun y => ?_⟩
  obtain ⟨v, h, e⟩ := b.surjOn y.2
  exact ⟨v, subset_closure h, ((co D _ w350410).2.2 v h).1.symm.trans (congrArg _ e)⟩

theorem v761929 : ∃ B, w012146 D.L D.y₀ D.y₀ B := by
  have p := D.mem
  have t := w507060 (e := -(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)) (by
    rw [neg_mul_neg, ← mul_assoc, ← pow_three', p.1, neg_mul])
  have r : (-(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)).rank = (ad D.L ℝ D.y₀).rank := le_antisymm
    (by rw [← mul_neg]; exact rank_mul_le_left _ _) (le_of_eq_of_le (by rw [mul_neg, ← pow_three, p.1, neg_neg])
      (rank_mul_le_right (ad D.L ℝ D.y₀) _))
  have u := congrArg re (w507060 (w529629 (w350410 (D := D))))
  have w504903 : (D.v132842 D.y₀).trace.re = 2⁻¹ * (-(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)).trace := by
    rw [w577540, w307075, v780494, ← map_mul, ← map_neg]
    simp [trace, Finset.mul_sum]
  rw [w504903, t, r, natCast_re] at u
  have v : (ad D.L ℝ D.y₀).rank = 2 * (D.v132842 D.y₀).rank := by
    have : ((ad D.L ℝ D.y₀).rank : ℝ) = 2 * (D.v132842 D.y₀).rank := by linarith
    exact_mod_cast this
  let b := Module.finBasisOfFinrankEq ℂ (D.v132842 D.y₀).mulVecLin.range (n := w293545 D.L D.y₀)
    (show (D.v132842 D.y₀).rank = (ad D.L ℝ D.y₀).rank / 2 by omega)
  refine ⟨fun i j => (b j).1 i, w350410, Matrix.ext fun i j => ?_, ?_⟩
  · obtain ⟨w, e⟩ := (b j).2
    refine congrFun (?_ : w871141 (ad D.L ℝ D.y₀) *ᵥ (b j).1 = I • (b j).1) i
    rw [← e, mulVecLin_apply, mulVec_mulVec, ← w307075, w400558 w350410, smul_mulVec]
  · rw [← rank_transpose]
    exact (LinearIndependent.rank_matrix (b.linearIndependent.map' _ (Submodule.ker_subtype _))).trans (Fintype.card_fin _)

theorem w911733 {B : w196953 D.L D.y₀} (h : w012146 D.L D.y₀ D.y₀ B) (M : w427199 D.n ℂ) :
    (v879687 (D.v132842 D.y₀) M).det * ((of B)ᴴ * w825663 D.L ℂ * of B).det = ((of B)ᴴ * w825663 D.L ℂ * (M * of B)).det := by
  have s := w561160 h
  have a := w051792 (D := w871141 _) h.2.1
  rw [← w307075, ← w577540] at s a
  have e : v879687 (D.v132842 D.y₀) M = 1 + of B * (((of B)ᴴ * w825663 D.L ℂ * of B)⁻¹ * ((of B)ᴴ * w825663 D.L ℂ) * ((M - 1) * D.v132842 D.y₀)) := by
    rw [← Matrix.mul_assoc (of B), ← s, v879687, sub_mul, mul_sub, one_mul, w529629 w350410, mul_assoc]
    abel
  rw [e, det_one_add_mul_comm, mul_comm, ← det_mul, Matrix.mul_assoc (_ * _)⁻¹, Matrix.mul_assoc (_ * _)⁻¹,
    Matrix.mul_add, mul_nonsing_inv_cancel_left _ _ (w174642.w942788.v376252 h).isUnit, Matrix.mul_one,
    Matrix.mul_assoc _ (_ * D.v132842 _), Matrix.mul_assoc (M - 1), a,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, add_sub_cancel]

theorem w958022 (hc : w725101) (co : w264051) (fr : w846000) (w962180 : w876214) (hy : y ∈ D.X) (ne : y ≠ D.y₀) : v376252 D y < 1 := by
  obtain ⟨b, h, rfl⟩ := (hc _ D.L _ D.mem).1.surjOn hy
  obtain ⟨s, t, c, f, ht, -⟩ := fr _ D.L _ D.mem b h.1
  obtain ⟨B, hB⟩ := v761929 (D := D)
  have e := w962180 _ D.L _ D.mem b h s t c f B hB
  have a := w911733 hB (v201174 D (Lie.w100606 D.L (Lie.w596062 D.L D.y₀ b)) * Lie.w100606 D.L (Lie.w596062 D.L D.y₀ b))
  rw [Matrix.mul_assoc (v201174 _ _), ← Matrix.mul_assoc _ (v201174 _ _), Matrix.mul_assoc _ _ (v201174 _ _),
    show ∀ M, w825663 D.L ℂ * v201174 D M = Mᴴ * w825663 D.L ℂ from fun M => mul_nonsing_inv_cancel_left _ _ w450018,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  have q : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 h i) two_ne_zero)
  rw [w156719, E, ((co D _ w350410).2.2 b h).1]
  refine (congrArg norm (mul_right_cancel₀ (w174642.w942788.v376252 hB) a)).trans_lt ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
  refine (Finset.prod_lt_prod_of_nonempty₀ (g := fun _ => 1) (fun i _ => Real.rpow_pos_of_pos (q i) _) (fun i _ =>
    Real.rpow_lt_one (q i).le (sub_lt_self _ (pow_pos (f.pos i).1 2)) ?_)
    (Finset.nonempty_iff_ne_empty.2 fun z => ne ?_)).trans_eq Finset.prod_const_one
  · have p := D.mem.2.dotProduct_mulVec_pos (f.pos i).2.1
    have k : (1 + ad D.L ℝ D.y₀ ^ 2) *ᵥ c i = 0 := (f.pos i).2.2.1
    rwa [star_trivial, neg_mulVec, ← mulVec_mulVec, two_smul, ← add_assoc, add_mulVec, k, zero_add,
      eq_neg_of_add_eq_zero_right ((add_mulVec _ _ _).symm.trans k), one_mulVec, mulVec_neg, neg_neg] at p
  · rw [f.sum, z, Finset.sum_empty, Lie.w389865, w945512, map_zero]
    simp

abbrev w744003 (hx : x ∈ D.X) : w063846 := ⟨D.n, D.L, x, v749107 hx⟩
theorem w088943 (hx : x ∈ D.X) : (w744003 hx).X = D.X := (connectedComponentIn_eq hx).symm
theorem v569334 (ch : w722121) (w109143 : w781405) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    v376252 (w744003 hx) y * ‖D.w825404 (w595371 D x) y‖ ^ 2 = v376252 D x * v376252 D y := by
  obtain ⟨a, t, p⟩ := w667821 (D := w744003 hx) ch w109143 ((w088943 hx).ge hy)
  have m : ∀ M, ‖D.w825404 (v201174 D (E D x) * M) x‖ = v376252 D x * ‖(v879687 (D.v132842 x) M).det‖ := fun M => by
    rw [w917342, (w171605 ch w109143 hx).det (w171605 ch w109143 hx).v201174, norm_mul, w156719]
  have e1 := m (E (w744003 hx) y)
  have e2 := m (v201174 D (E (w744003 hx) y) * E (w744003 hx) y)
  rw [w984706 ch w109143 hx a ⟨hy, t.2⟩, w961827 ((congrArg (· * D.v132842 x) (show D.v132842 x * _ = D.v132842 x from p)).trans (w529629 hx)), det_one, norm_one, mul_one, norm_mul,
    w119034] at e1
  rw [← mul_assoc, w652340 ch w109143 hx a ⟨hy, t.2⟩] at e2
  refine mul_left_cancel₀ (w668820 ch w109143 hx).ne' ?_
  rw [← mul_assoc, (congrArg _ (w156719 (D := w744003 hx) y)).trans e2.symm, ← e1, w595371]
  ring

theorem w151749 : w686899 fun y : w295602 D.n ℝ => ((1 + ‖y‖)⁻¹, (1 + ‖y‖)⁻¹ • y) :=
  have p : ∀ y : w295602 D.n ℝ, 0 < 1 + ‖y‖ := fun y => by positivity
  (w686899.v376669 fun y => (Real.norm_of_nonneg (inv_pos.2 (p y)).le).trans_le
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg y)))).v227210 (w686899.v376669 (C := 1) fun y => by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (p y)).le]
      exact (inv_mul_le_one₀ (p y)).2 (le_add_of_nonneg_left zero_le_one))

theorem low (P : w427199 D.n ℂ) : ∃ C, ∀ y : w295602 D.n ℝ, ‖(v879687 P (D.v132842 y)).det‖ ≤ C * (1 + ‖y‖) ^ (2 * D.n) := by
  have w032096 := (w442278 (D := D)).comp (w836294.comp (continuous_snd (X := ℝ)))
  have cr := continuous_ofReal.comp (continuous_fst (Y := w295602 D.n ℝ))
  obtain ⟨C, h⟩ := (w151749.map (φ := fun p => ‖(P * -((2 : ℂ)⁻¹ • (((p.1 : ℂ) * I) • D.w046811 p.2 + D.w046811 p.2 ^ 2)) * P +
      (p.1 : ℂ) ^ 2 • (1 - P)).det‖) (((continuous_const.matrix_mul ((((cr.mul continuous_const).smul w032096).add
        (w032096.pow 2)).const_smul (2 : ℂ)⁻¹).neg).matrix_mul continuous_const).add
          ((cr.pow 2).smul continuous_const)).matrix_det.norm
    (f' := fun y => (1 + ‖y‖)⁻¹ ^ (2 * D.n) * ‖(v879687 P (D.v132842 y)).det‖) fun y => by
      dsimp only
      generalize (1 + ‖y‖)⁻¹ = s
      rw [show D.w046811 (s • y) = (s : ℂ) • D.w046811 y from (congrArg (ad D.L ℂ) (funext fun _ => ofReal_mul _ _)).trans
        (L.w758509 (s : ℂ) (v337716 y)), pow_mul, ← sq_abs, ← Real.norm_eq_abs, ← norm_real, ← norm_pow, ← norm_pow, ← norm_mul]
      refine congrArg _ (((det_smul _ _).trans (by rw [Fintype.card_fin])).symm.trans (congrArg _ ?_))
      simp only [v879687, w063846.v132842, smul_pow, mul_neg, neg_mul, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul]
      module).le
  exact ⟨C, fun y => by rw [mul_comm, ← inv_mul_le_iff₀ (by positivity), ← inv_pow]; exact h y⟩

theorem w536605 {ι κ : Type} [Fintype κ] {A : ι → Matrix κ κ ℝ} (h : w686899 A) : ∃ C, ∀ i p q, |A i p q| ≤ C :=
  let ⟨C, e⟩ := (h.map (continuous_norm (E := κ → κ → ℝ)) fun _ => rfl).le
  ⟨C, fun i p q => ((norm_le_pi_norm (A i p) q).trans (norm_le_pi_norm (G := fun _ => κ → ℝ) (A i) p)).trans (e i)⟩

theorem w713683 {g : w427199 D.n ℝ} (a : v298013 D g) (y : w295602 D.n ℝ) : D.w569409 (g *ᵥ y) = g⁻¹ᵀ * (D.w569409 y * g⁻¹) := by
  have e := mul_nonsing_inv g a.1
  have k := (L.w954675.v308409 a.2 e).w825663 (nonsing_inv_mul g a.1)
  refine (congrArg (fun M => -(w825663 D.L ℝ * M)) (L.w954675.w178655 (y := y) a.2 e)).trans ?_
  rw [w063846.w569409, neg_mul, mul_neg, ← L.w178655]
  nth_rw 1 [← k]
  simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ a.1]

theorem v818318 : ∃ C, ∀ g, v298013 D g → ∀ i j, |g i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) := by
  obtain ⟨C, h⟩ := w536605 (w151749.map (φ := fun p => -(w825663 D.L ℝ * (p.1 ^ 2 • 1 + (2 : ℝ) • ad D.L ℝ p.2 ^ 2)))
    (continuous_const.matrix_mul (((continuous_fst.pow 2).smul continuous_const).add
      ((((w447472 D.L ℝ).continuous_of_finiteDimensional.comp continuous_snd).pow 2).const_smul (2 : ℝ)))).neg
    (f' := fun y => (1 + ‖y‖)⁻¹ ^ 2 • D.w569409 y) fun y => by
      simp only [w063846.w569409, L.w758509, smul_pow, mul_add, Matrix.mul_smul]
      module)
  have c1 : w686899 fun g : {g : w427199 D.n ℝ // v298013 D g} => (1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1⁻¹ :=
    w686899.v361912 fun p => w686899.v361912 fun q => w686899.v376669 fun g => by
      have := h (g.1 *ᵥ D.y₀) q q
      rw [w713683 g.2, sq, ← smul_mul_smul_comm, ← Matrix.mul_smul, ← transpose_smul] at this
      exact (v805736.w418758.w885205 D.mem.2 (fun k => ((1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1⁻¹) k q) p).trans
        (add_le_add le_rfl (le_of_abs_le this))
  obtain ⟨C₁, h₁⟩ := w536605 c1
  obtain ⟨C₂, h₂⟩ := w536605 (c1.map (φ := fun M => (w825663 D.L ℝ)⁻¹ * (Mᵀ * w825663 D.L ℝ)) (continuous_const.matrix_mul
    (continuous_id.matrix_transpose.matrix_mul continuous_const)) (f' := fun g => (1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1) fun g => by
      have k := congrArg (· * g.1) ((L.w954675.v308409 g.2.2 (mul_nonsing_inv _ g.2.1)).w825663 (nonsing_inv_mul _ g.2.1))
      simp only [nonsing_inv_mul_cancel_right _ _ g.2.1] at k
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, k,
        nonsing_inv_mul_cancel_left _ _ (w084195 (R := ℝ) D.mem).isUnit])
  have u : ∀ s a : ℝ, 0 < s → |s⁻¹ * a| ≤ max C₂ C₁ → |a| ≤ max C₂ C₁ * s := fun s a p e => by
    rwa [abs_mul, abs_of_pos (inv_pos.2 p), inv_mul_le_iff₀' p] at e
  exact ⟨_, fun g a i j => ⟨u _ _ (by positivity) (le_max_of_le_left (h₂ ⟨g, a⟩ i j)),
    u _ _ (by positivity) (le_max_of_le_right (h₁ ⟨g, a⟩ i j))⟩⟩

theorem w049875 {g : w427199 D.n ℝ} (a : w379299 D g) : w379299 D g⁻¹ := by
  have i := L.w954675.v308409 a.1.2 (mul_nonsing_inv g a.1.1)
  refine ⟨⟨isUnit_nonsing_inv_det _ a.1.1, i⟩, fun y hy => ?_⟩
  exact (isPreconnected_connectedComponentIn.image (g⁻¹ *ᵥ ·)
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨_, a.2 _ w350410, by simp only [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]⟩
      (by rintro _ ⟨w, h, rfl⟩; exact i.w715738 (nonsing_inv_mul g a.1.1) (v749107 h)) ⟨y, hy, rfl⟩

theorem w393001 (ch : w722121) (w109143 : w781405) (hc : w725101) (co : w264051) (fr : w846000) (w962180 : w876214) : w731612 := fun D => by
  refine ⟨fun g a x hx y t => ⟨fun z => ?_, w984706 ch w109143 hx a t, ?_⟩,
    fun g a => ⟨w049875 a, fun y hy => ⟨a.2 y hy, by rw [L.w801708, sub_self, mulVec_zero]⟩⟩,
    fun γ h => ⟨⟨isUnit_det_of_right_inverse (w619373 γ).1, w787498 h⟩, fun y hy => h.2.subset ⟨y, hy, rfl⟩⟩,
    fun x hx y hy ne => ?_, ?_⟩
  · have := w984706 ch w109143 hx a t g⁻¹
    rw [z, mul_zero, nonsing_inv_mul _ a.1, w917342, one_mul, w961827 (by rw [(w667821 ch w109143 hx).2.2, w529629 w350410]), det_one] at this
    exact one_ne_zero this
  · have k := congrArg conjTranspose (congrArg transpose (congrArg transpose
      (L.w954675.w825663 a.2 (mul_nonsing_inv g a.1))))
    rw [transpose_transpose, transpose_transpose, conjTranspose_mul, conjTranspose_mul, w072770] at k
    rw [← w652340 ch w109143 hx a t, w119034, w595371, inv_eq_left_inv (B := v201174 D g) (by
      rw [v201174, mul_assoc, mul_assoc]
      exact (congrArg _ k).trans (nonsing_inv_mul _ w450018))]
  · have k := v569334 ch w109143 hx hy
    have p := mul_pos (w668820 ch w109143 hx) (w668820 ch w109143 hy)
    rw [← k] at p ⊢
    exact mul_lt_of_lt_one_left (pos_of_mul_pos_right p (norm_nonneg _))
      (w958022 (D := w744003 hx) hc co fr w962180 ((w088943 hx).ge hy) ne.symm)
  obtain ⟨C₁, h₁⟩ := size ((w463929 (D := D) hc co).map w697890 fun _ => rfl) fun y => w171605 ch w109143 y.2
  obtain ⟨C₂, h₂⟩ := low (D.v132842 D.y₀)
  obtain ⟨C₃, h₃⟩ := ((w463929 (D := D) hc co).map continuous_norm fun _ => rfl).le
  obtain ⟨C₄, h₄⟩ := v818318 (D := D)
  obtain ⟨C, b₁, b₂, b₃, b₄⟩ : ∃ C, C₁ ≤ C ∧ C₂ ≤ C ∧ C₃ ≤ C ∧ C₄ ≤ C := ⟨max (max C₁ C₂) (max C₃ C₄), by simp⟩
  refine ⟨C, 2 * D.n, fun y hy => ⟨w668820 ch w109143 hy, ?_, (w156719 y ▸ h₁ ⟨y, hy⟩ :).trans b₁, ?_, (h₃ ⟨y, hy⟩).trans b₃⟩,
    fun g a i j => (h₄ g a.1 i j).imp (·.trans (by gcongr)) (·.trans (by gcongr))⟩
  · rcases eq_or_ne y D.y₀ with rfl | ne
    · have := w681439 (D := D) ch w109143 w350410
      rw [w961827 (by rw [w529629 w350410, w529629 w350410]), det_one, norm_one, mul_one] at this
      exact this.le
    · exact (w958022 hc co fr w962180 hy ne).le
  · refine ((w681439 ch w109143 hy).symm.trans (mul_comm _ _)).trans_le
      (mul_le_mul_of_nonneg_right ((h₂ y).trans (by gcongr)) (norm_nonneg _))

end w581521.w964983.P
