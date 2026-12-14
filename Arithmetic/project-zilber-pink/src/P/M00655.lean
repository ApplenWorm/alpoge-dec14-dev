import P.M35993
import P.M96860

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846 TrivSqZeroExt
section
variable {p n l m : ℕ} {H : w692049.w555103 n l} {R A A' : Type} [CommRing R] [CommRing A] [CommRing A'] {a : w151962 n m R}
theorem w568236.map {I : Ideal A} {I' : Ideal A'} {x x' : R →+* A} {Y} (h : w568236 H a I x x' Y) (f : A →+* A') (hf : I ≤ I'.comap f) :
    w568236 H a I' (f.comp x) (f.comp x') (Y.map f) := by
  obtain ⟨h1, q, h2, h3⟩ := h
  refine ⟨fun r => (map_sub f _ _ ▸ Ideal.mem_comap.1 (hf (h1 r)) :), fun J => f (q J), fun J => by simpa using congrArg f (h2 J),
    fun k => (h3 k).mono fun N h i j => ?_⟩
  have := Ideal.le_comap_pow f k (Ideal.pow_right_mono hf k (h i j))
  simpa [Matrix.sum_apply] using this
theorem w664428.map {φ : A →+* A} {φ' : A' →+* A'} {x : R →+* A} {G} (h : w664428 p H a φ x G) (f : A →+* A')
    (e : f.comp φ = φ'.comp f) : w664428 p H a φ' (f.comp x) (G.map f) := by
  obtain ⟨Y, t, rfl⟩ := h
  have := t.map f (I' := Ideal.span {(p : A')}) ((Ideal.span_singleton_le_iff_mem _).2
    (Ideal.mem_comap.2 (map_natCast f p ▸ Ideal.mem_span_singleton_self _)))
  rw [← RingHom.comp_assoc x φ f, e] at this
  exact ⟨_, this, Matrix.map_mul⟩
theorem v511422 {κ ι : Type} [Field κ] [Fintype ι] {I : Ideal R} (π : R →+* κ) (d : Fin m → Derivation ℤ R R) (t : Fin m → R)
    (dt : ∀ i j, d i (t j) = if i = j then 1 else 0) (hI : ∀ r ∈ I, π r = 0 ∧ ∀ i, π (d i r) = 0) (f : ι → R) (h : (R ⧸ I)ˣ)
    (h1 : h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk I (f j)))
    (h2 : (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk I (f j)))).subtype.Etale) :
    ∃ s : Fin m → ι, π (Matrix.of fun i j => d i (f (s j))).det ≠ 0 := by
  classical
  let M : Matrix (Fin m) ι κ := .of fun i j => π (d i (f j))
  have li : LinearIndependent κ M.row := Fintype.linearIndependent_iff.2 fun c hc k => by
    let φ : (Fin m → κ) → R →+* TrivSqZeroExt κ κ := fun c =>
      { toFun := fun r => inl (π r) + inr (∑ i, c i * π (d i r))
        map_one' := by simp
        map_mul' := fun r s => by
          ext
          · simp
          · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_mul, fst_add, fst_inl, fst_inr, add_zero, Derivation.leibniz, map_add,
              smul_eq_mul, map_mul, op_smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
        map_zero' := by simp
        map_add' := fun r s => by ext <;> simp [mul_add, Finset.sum_add_distrib] }
    let ψ := fun c => Ideal.Quotient.lift I (φ c) fun r h => by simp [φ, (hI r h).1, (hI r h).2]
    have e1 : Set.EqOn (ψ c) (ψ 0) (Set.range fun j => Ideal.Quotient.mk I (f j)) := by
      rintro _ ⟨j, rfl⟩
      have := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp [ψ, φ, show ∑ i, c i * π (d i (f j)) = 0 from this]
    have e2 := RingHom.eqOn_set_closure (s := insert h⁻¹.1 _) fun x m => m.elim
      (fun f => f ▸ left_inv_eq_right_inv (a := ψ c h) (by rw [← map_mul, h.inv_mul, map_one])
        (by rw [RingHom.eqOn_set_closure e1 h1, ← map_mul, h.mul_inv, map_one])) fun f => e1 f
    let S := Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk I (f j)))
    haveI : Algebra.Etale S (R ⧸ I) := h2
    letI : Algebra S (TrivSqZeroExt κ κ) := ((ψ 0).comp S.subtype).toAlgebra
    have := Algebra.FormallyUnramified.ext' (R := S) (fstHom κ κ κ).toRingHom ⟨2, by
      rw [sq, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
      intro r hr s hs
      refine TrivSqZeroExt.ext ?_ ?_ <;> simp [show r.fst = 0 from hr, show s.fst = 0 from hs]⟩
      ⟨ψ c, fun s => e2 s.2⟩ ⟨ψ 0, fun _ => rfl⟩ fun x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp [ψ, φ]
    simpa [ψ, φ, dt, apply_ite π] using congrArg snd (DFunLike.congr_fun this (Ideal.Quotient.mk I (t k)))
  obtain ⟨ι', s, hs, e, w341340⟩ := exists_linearIndependent' κ M.col
  haveI := Fintype.ofInjective s hs
  have c : Fintype.card ι' = m := by
    rw [← finrank_span_eq_card w341340, e, ← rank_eq_finrank_span_cols, li.rank_matrix, Fintype.card_fin]
  let g := (Fintype.equivFinOfCardEq c).symm
  refine ⟨s ∘ g, ?_⟩
  rw [RingHom.map_det]
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (w341340.comp g g.injective))).ne_zero
end
theorem Loc.v122109 {p : ℕ} (e : Loc p) {x : ℂ} (h : e.v.ν x = 1) : e.w.V.valuation x = 1 :=
  ((ValuationSubring.valuation_le_one_iff _ _).2 ((e.w285451 x).2 h.le)).antisymm (not_lt.1 fun a => (e.v269580.1 a).ne h)

theorem v929462 (w644784 : w460388) (w213413 : w183076) (fb : w920562) (w589173 : w851932.w850733) (grp : w993993) (w042884 : w049651) : w006228 := fun D C g w996693 => by
  obtain ⟨c1, -, w213413⟩ := w213413 D C g w996693
  obtain ⟨c2, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨w915672, -, w589173⟩ := w589173 D C g w996693
  obtain ⟨w905775, -, grp⟩ := grp D C g w996693
  obtain ⟨w383179, -, w042884⟩ := w042884 D C g w996693
  refine ⟨c1 + c2 + w915672 + w905775 + w383179 + 1, by omega, fun p hp e eg hc y u ⟨hy, ⟨T, hT, hν⟩, hq⟩ m0 => ?_⟩
  obtain ⟨γ, w513058, w573261⟩ := (grp p e eg (by omega)).2.2.2.1 _ _ _ m0
  replace w213413 := w213413 p e eg (by omega) 3
  replace w589173 := w589173 p e eg (by omega) 3
  replace w042884 := (w042884 p e eg (by omega)).2
  subst eg
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₁, h1⟩ := Function.ne_iff.1 (B.model.ne y hy)
  haveI : Nonempty _ := ⟨i₁⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => e.v.ν (C.θ 3 y i)
  have h2 : 0 < e.v.ν (C.θ 3 y i) := (e.v.ν.pos h1).trans_le (hi i₁)
  have h3 : ∀ j, e.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := fun j => by rw [map_div₀]; exact div_le_one_of_le₀ (hi j) h2.le
  have ch : w933418.w151962 e.w C i y := ⟨hy, e.v.ν.pos_iff.1 h2, fun j => (e.w285451 _).2 (h3 j), T, hT, fun j hj => e.v122109 (by
    rw [w692049.v558972, (ciSup_le hi).antisymm (le_ciSup (Finite.bddAbove_range fun i => e.v.ν (C.θ 3 y i)) i),
      ← div_eq_one_iff_eq (pow_pos h2 _).ne', ← map_pow, ← map_div₀, ← Finset.prod_const, ← Finset.prod_div_distrib,
      ← Finset.mul_prod_erase _ _ hj, map_mul] at hν
    exact (h3 j).antisymm (hν.ge.trans (mul_le_of_le_one_right (e.v.ν.nonneg _)
      ((e.w285451 _).1 (prod_mem fun k _ => (e.w285451 _).2 (h3 k))))))⟩
  have fx : ∀ i j, e.v.σ (C.θ 3 y i / C.θ 3 y j) = C.θ 3 y i / C.θ 3 y j := fun i j => sub_eq_zero.1 (e.v.ν.eq_zero.1
    ((le_of_forall_pos_le_add fun ε h => by
      obtain ⟨q, k⟩ := hq i j _ (half_pos h)
      have := e.v.ν.sub_le (e.v.σ (C.θ 3 y i / C.θ 3 y j)) q (C.θ 3 y i / C.θ 3 y j)
      rw [e.v.ν.map_sub q, show ∀ a, e.v.σ a - (q : ℂ) = e.v.σ (a - q) from fun a => by rw [map_sub, map_ratCast], (e.v.fr _).1] at this
      linarith).antisymm (e.v.ν.nonneg _)))
  obtain ⟨a, ha, x, E, on, fr⟩ := e.w369873.w156588 1 i y one_pos ch fun j => e.v269580.2 (by
    have := (e.v.fr _).2 (h3 j)
    rw [pow_one]
    rwa [fx, e.v.ν.map_sub] at this)
  obtain ⟨i₀, f, co, -⟩ := e.w369873.fn 3 a ha
  let σ' : e.w.V →+* e.w.V := (e.v.σ.toRingHom.comp e.w.V.subtype).codRestrict e.w.V fun a =>
    (e.w285451 _).2 ((e.v.fr _).1.trans_le ((e.w285451 _).1 a.2))
  have w986635 : σ'.comp x = x := by
    obtain ⟨y₁, E₁, w802905⟩ := e.w369873.all a ha (σ'.comp x)
    have k := co _ _ _ on
    have w456038 := co _ _ _ w802905
    obtain ⟨γ₀, w702372, e0⟩ := (B.sep y₁ w456038.1.1 y hy).1 ⟨_, div_ne_zero k.1.2.1 w456038.1.2.1, funext fun j => by
      have : C.θ 3 y₁ j / C.θ 3 y₁ i₀ = C.θ 3 y j / C.θ 3 y i₀ := by rw [← w456038.2, ← fx, ← k.2]; rfl
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, this, mul_div_cancel₀ _ k.1.2.1]⟩
    refine ((a.w739387 x y E on y).1 ⟨i, ch, ch, fun _ _ _ => by simp⟩).unique ⟨⟨E₁ * w933418.v083616 (w430843 γ₀)⁻¹, ((a.fr _ _ _ w802905).2.2 _ _).2
      ⟨γ₀, w702372, e0, by rw [← K.w743427, Matrix.mul_assoc, ← w728465, K.w840396 (K.w316940 w702372), w501138, Matrix.mul_one]⟩⟩, fun r => ?_⟩
      ⟨⟨E, on⟩, fun _ => by simp⟩
    have := Valuation.map_add_lt _ (fr r) (e.v269580.2 ((e.v.fr _).2 ((e.w285451 _).1 (x r).2)))
    rw [pow_one, sub_add_sub_cancel', Valuation.map_sub_swap] at this
    exact this
  obtain ⟨h, h4, h5⟩ := e.w369873.eta 3 a ha i₀ f co
  have p0 : (p : IsLocalRing.ResidueField e.w.V) = 0 := (map_natCast (IsLocalRing.residue _) p).symm.trans
    ((IsLocalRing.residue_eq_zero_iff _).2 ((e.w.V.valuation_lt_one_iff _).2 e.w.lt))
  obtain ⟨s, hs⟩ := v511422 ((IsLocalRing.residue _).comp x) a.d a.t a.dt (fun r hr => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    simp [p0]) f h h4 h5
  obtain ⟨ξ, rfl⟩ := w589173 a ha x (fun j => f (s j)) ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 hs) fun j =>
    ⟨⟨⟨x (f (s j)), (e.hK.2 _).2 fun ε h => ((co _ _ _ on).2 (s j)).symm ▸ (hq _ _ ε h).elim fun q k =>
      ⟨q, SubfieldClass.ratCast_mem _ q, k⟩⟩, (x _).2⟩, rfl⟩
  have w874929 : e.w836620.comp ξ = ξ := RingHom.ext fun r => Subtype.ext (Subtype.ext ((e.hK.1 _).trans
    (congrArg Subtype.val (DFunLike.congr_fun w986635 r))))
  obtain ⟨φ, hφ⟩ := (w213413 a ha).1
  obtain ⟨⟨G, w605166, w392862⟩, w289551⟩ := fb ⊤ p e.μ hp.out (by omega) (fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    show |e.H.wt i ⬝ᵥ e.μ| ≤ 1
    rw [abs_le]
    omega) _ _ _ ((w213413 a ha).2 φ hφ).1 _ e.w836620 ξ (w644784.2 p e.toLoc).2.1 (w644784.2 p e.toLoc).2.2.2.1
  have w601798 : G.map e.w836620 = G := w392862 _ (by have := w605166.map e.w836620 rfl; rwa [w874929] at this)
  have u : IsUnit (G.map e.W.subtype) := by
    obtain ⟨k, a, rfl⟩ := (w289551 G w605166).1
    rw [Matrix.map_mul, w237790, diagonal_map (map_zero _)]
    refine (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => Ne.isUnit ?_)).mul (a.1.1.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have w156992 : ∀ k ∈ w784683 D p 3, ∀ h, h = 1 → w588642 (⟨y, k, E⟩ : w300491 e) a (e.ι.comp ξ) h := fun k hk h e1 =>
    ⟨ha, ⟨⟨i, ch⟩, hk.1⟩, _, Eq.rfl' _, hk, E, on, by rw [e1, Matrix.one_mul]⟩
  have mk : w704268 (⟨y, 1, E⟩ : w300491 e) 1 ((p : e.K) • (G.map e.W.subtype)⁻¹) := ⟨one_mem _, a, ξ,
    w156992 1 K.w932978 _ (Matrix.map_one _ (map_zero _) (map_one _)), φ, G, hφ, w605166, by
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.smul_mul, (w393052 u).2]⟩
  have wn := (w042884 _ _ _ mk).2.1
  rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at wn
  refine ⟨E, _, γ, w573261, rfl, ⟨1, one_mem _, isUnit_one, w801746.2 blockTriangular_one, mk⟩, ?_, w513058, ⟨a, _, _, 1, w156992 1 K.w932978 _ rfl,
    w156992 _ (K.w459576 K.w932978 w513058) _ (Matrix.map_one _ (map_zero _) (map_one _)),
    fun r => (congrArg Subtype.val (DFunLike.congr_fun w986635 r)).symm, y, _, γ, E, m0, w573261, ?_⟩, wn⟩
  · rw [Nat.cast_smul_eq_nsmul]
    refine (map_nsmul e.σ.toRingHom.mapMatrix p _).trans (congrArg (p • ·) ((map_inv' u e.σ.toRingHom).trans (congrArg _ ?_)))
    exact congrArg (·.map e.W.subtype) w601798
  · rw [show γ * (1 : w427199 D.n (w119390 p)) = 1 * γ by simp]
    exact Eq.rfl' _

end w581521.w380013
