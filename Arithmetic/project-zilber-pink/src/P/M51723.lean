import P.M25776

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w710869
open Matrix w063846
open L (w954675)
open w692049 (v080436 w277309 w962158)
variable {D : w063846} {p n : ℕ}
theorem w839284 (hp : p.Prime) (h3 : 3 < p) {Φ : w427199 n ℚ} {z : w295602 n ℚ} {a : w427199 n (w119390 p)}
    (h : ∀ M, v080436 p M → ∃ v, w929197 M (w342685 p v) a ∧ (Φ * v) *ᵥ z = 0) : (w342685 p Φ * a) *ᵥ w929975 p z = 0 := by
  let Z : w427199 n ℚ := .of fun i _ => z i
  obtain ⟨d, A, d0, -, e⟩ := w876982 (p := p) ∅ one_pos (α := Φ) nofun
  obtain ⟨d', A', w761428, -, e'⟩ := w876982 (p := p) ∅ one_pos (α := Z) nofun
  rw [Nat.cast_one, one_smul] at e e'
  have : ((d * d' : ℕ) : w119390 p) • (w342685 p Φ * a * w342685 p Z) = 0 := w773678 hp h3 fun M l => w206640.2 fun q => by
    obtain ⟨v, c, k⟩ := h M l
    have := ((w270846 ⟨A, e.symm⟩).mul (w206640.1 c q).symm one_pos.le (norm_nonneg _)).mul (w270846 ⟨A', e'.symm⟩) (by positivity) one_pos.le
    rwa [one_mul, mul_one, smul_mul_assoc, smul_mul_smul_comm, ← Nat.cast_mul, mul_sub, sub_mul, ← w439922, ← w439922,
      show Φ * v * Z = 0 from Matrix.ext fun i j => congrFun k i, w237476 0, map_zero, smul_sub, smul_zero] at this
  exact funext fun i => funext fun q => norm_le_zero_iff.1 ((w783424 (r := 0) (mul_pos d0 w761428)).1 (w486274 this fun _ _ => by simp) i i)
theorem w191457 {t θ N y} (h : w385834 D t θ N) (e : ad D.L ℝ y *ᵥ w729349 (w684624 t) = 0) : w933418.v159054 θ y = y := by
  have f := fun a => (pow_one θ ▸ (h.2.2 1 one_pos).2 a).2
  by_cases z : w684624 t = 0
  · exact w578470 (w889875 y) fun a _ => f a (by rw [z, L.w611040, zero_mulVec])
  have k : ∀ α ∈ Algebra.adjoin ℚ {ad D.L ℚ (w684624 t)}, ∃ c : ℚ, w933418.v159054 α y = c • y ∧ α *ᵥ w684624 t = c • w684624 t := fun α m => by
    induction m using Algebra.adjoin_induction with
    | mem x m =>
      rw [L.w605519, neg_eq_zero, v286093.w691207] at e
      exact ⟨0, m ▸ e.trans (zero_smul _ _).symm, m ▸ (L.w567354 _).trans (zero_smul _ _).symm⟩
    | algebraMap r => exact ⟨r, funext fun i => by simp [w933418.v159054, algebraMap_eq_diagonal, diagonal_map, mulVec_diagonal, Rat.smul_def],
        by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add x y _ _ a b =>
      obtain ⟨c, a, a'⟩ := a; obtain ⟨d, b, b'⟩ := b
      exact ⟨c + d, by rw [add_smul, ← a, ← b, w933418.v159054, Matrix.map_add _ Rat.cast_add, add_mulVec]; rfl, by rw [add_mulVec, add_smul, a', b']⟩
    | mul x y _ _ a b =>
      obtain ⟨c, a, a'⟩ := a; obtain ⟨d, b, b'⟩ := b
      exact ⟨d * c, by rw [w354353, b, mul_smul, ← a]; exact mulVec_smul _ _ _, by rw [← mulVec_mulVec, b', mulVec_smul, a', mul_smul]⟩
  obtain ⟨c, a, b⟩ := k θ h.2.1
  rw [a, smul_left_injective ℚ z (b.symm.trans ((f _ (L.w567354 _)).trans (one_smul _ _).symm)), one_smul]
theorem w163298 (w361913 : w632955 fun e c => w915899 e c) (grp : w993993) (red : w883958) (w857745 : w260610) (w401430 : w700457) (w480758 : w216203) : w301010 := fun D C g₀ w996693 => by
  obtain ⟨c1, -, grp⟩ := grp D C g₀ w996693
  obtain ⟨c2, -, red⟩ := red D C g₀ w996693
  obtain ⟨w915672, w179563, w857745⟩ := w857745 D C g₀ w996693
  obtain ⟨w905775, -, w361913⟩ := w361913 D C g₀ w996693
  refine ⟨c1 + c2 + w915672 + w905775 + 3, by omega, fun p hp e eg hc P b γ u t θ N W w 𝔱 V x bs mk w573261 cN w456816 w595534 lw ⟨wK, ⟨x₀, w382937⟩, tg⟩ hx tV hw => ?_⟩
  have h3 : 3 < p := by omega
  have ga := (grp p e eg (by omega)).2.1
  obtain ⟨r1, r2, -⟩ := red p e eg (by omega)
  replace w857745 := (w857745 p e eg (by omega)).2
  obtain ⟨w, rfl⟩ := isUnit_nonsing_inv_iff.1 (w857745 _ wK.1).1.1
  have w637697 := (w857745 _ bs.2.2.2.1.1).1
  obtain ⟨γ, rfl⟩ := w637697.1
  obtain ⟨θ, rfl⟩ := w962158.v791575 (w739145 w456816.1)
  simp only [w878625, ← coe_units_inv, inv_inv] at wK tg
  have w080424 : w015127 1 w := (w475503 wK).v308409
  have w661122 : w954675 D.L w.1 := w954675.v308409 (w857745 _ wK.1).1.2 w.inv_mul
  have w289069 : Commute γ (w705934 p θ) := Units.ext (w876351 w456816.2.1 w637697 (w040802 hp.out h3 w573261 (w401430 D C _ _ _ mk t w595534)))
  have w364621 : Commute w (w705934 p θ) := Units.ext (w876351 w456816.2.1 ⟨w.isUnit, w661122⟩ (by
    have := w839284 hp.out h3 (Φ := 1) (z := w684624 t) (a := w.1 - 1) fun M l => ⟨w277309 (W M).1 - 1, w206640.2 fun q => by
      rw [w391579, w410623, sub_sub_sub_cancel_right]; exact w206640.1 (lw M l.1 l.2.2) q, by
      rw [one_mul, sub_mulVec, one_mulVec, sub_eq_zero]; exact (v286093.w680328 _ _).symm.trans (congrArg w684624 (hw M l).1)⟩
    rwa [w410623, one_mul, sub_mulVec, one_mulVec, sub_eq_zero] at this))
  have w596470 := K.w803180 (p := p) w456816.1
  have fx : ∀ η, w381933 e γ (w705934 p θ) η → ∀ z ∈ 𝔱, (w⁻¹ * η * w).1 *ᵥ w929975 p z = w929975 p z := fun η a z m =>
    (mulVec_mulVec _ _ _).symm.trans ((tg _ a.1).1.1 ⟨congrArg Units.val a.2.1, congrArg Units.val a.2.2⟩ z m)
  refine ⟨hx, fun z m => by_contra fun k => ?_, hw, fun N₁ g lv hg gt dg w924294 => (w059429 (θ := w705934 p θ) (w361913 p e eg (by omega)) w661122 w080424 bs ⟨w596470, ?_, w289069⟩
    (w318890 (w739145 w456816.1)) w573261 (fun M l => lw M l.1 l.2.2) _ (fun s a b η c => ?_) lv hg (w876351 w456816.2.1
      ⟨(w962158.v791575 dg).map (w626589 p).mapMatrix, w883293 (w626589 p) hg.1⟩ (by rw [w847931, gt])) dg w924294).trans
    (Nat.cast_le.2 (Nat.pow_le_pow_right (mul_pos w456816.1.1 hp.out.pos) (by omega)))⟩
  · obtain ⟨φ, a, b⟩ := V.exists_dual_map_eq_bot_of_notMem k inferInstance
    have := (Submodule.span_le (p := LinearMap.ker (w342685 p (LinearMap.toMatrix' (φ.smulRight z)) * w⁻¹.1).mulVecLin)).2 (by
      rintro _ ⟨v, mv, rfl⟩
      refine w839284 hp.out h3 fun M l => ⟨w277309 (W M)⁻¹.1, w206640.2 fun q => K.w291191 (w206640.1 (lw M l.1 l.2.2) q) (norm_nonneg _)
        (w705934 p (v665522 (Int.castRingHom ℚ) (W M))).inv_mul w.mul_inv (w688415 _) (w433190.1 w080424 q).2, ?_⟩
      have i : ∀ v, w277309 (W M)⁻¹.1 *ᵥ w277309 (W M).1 *ᵥ v = v := fun v => by
        rw [mulVec_mulVec, ← w418333, Units.inv_mul, K.w086039, one_mulVec]
      obtain ⟨v', e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((w277309 (W M).1).mulVecLin.restrict (hw M l).2) from
        fun _ _ e => Subtype.ext ((i _).symm.trans ((congrArg (_ *ᵥ ·.1) e).trans (i _)))) ⟨v, mv⟩
      rw [← mulVec_mulVec, ← show w277309 (W M).1 *ᵥ v'.1 = v from congrArg Subtype.val e, i, LinearMap.toMatrix'_mulVec,
        LinearMap.smulRight_apply, show φ v' = 0 from b.le ⟨_, v'.2, rfl⟩, zero_smul]) (tV z m)
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Units.inv_mul_cancel_right, w847931, LinearMap.toMatrix'_mulVec] at this
    exact smul_ne_zero a (fun e : z = 0 => k (e ▸ V.zero_mem)) (w651213 (this.trans (funext fun _ => funext fun _ => Rat.cast_zero.symm)))
  · obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact (((r2 _ _).2 (r1 P ok).1).2.1 ⟨P.y, P.a * w342685 p θ, P.E * w933418.v083616 θ⁻¹.1⟩ (.inr ⟨N, cN, θ, w456816.1, (w191457 w456816 w595534).symm,
      by rw [a1, one_mul, mul_one], by rw [Matrix.mul_assoc, ← w728465, θ.inv_mul, w501138, Matrix.mul_one]⟩)).v761929 _
  obtain ⟨t₀, m, k⟩ := w480758 D 𝔱 x₀ s w382937 ⟨a, ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero, b⟩
  refine Units.ext (w876351 k ⟨Units.isUnit _, ((w661122.v308409 w.mul_inv).mul (w857745 _ (c.elim (· ▸ w596470) (ga ·.1))).1.2).mul w661122⟩
    (c.elim (fun c => ?_) (fx _ · _ m)))
  have := fx (w705934 p θ ^ w915672) ⟨(w857745 _ w596470).2, w289069.symm.pow_left _, .pow_self _ _⟩ _ m
  rw [(w364621.pow_right _).inv_mul_cancel, ← map_pow] at this
  rw [c, w364621.inv_mul_cancel]
  exact (w847931 _ _).trans (congrArg _ ((pow_one θ.1 ▸ (w456816.2.2 1 one_pos).2 _).2 (((w456816.2.2 _ w179563).2 _).1 (w651213 ((w847931 _ _).symm.trans this)))))

end w581521.w380013.w710869
