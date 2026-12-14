import P.M20782

noncomputable section

open MvPolynomial w341306

namespace w675311

namespace w811975

theorem up {N n a : ℕ} {L k : Type} [CommRing L] [Field k] {e : ℕ} (f : ℕ) {δ : w915440 N n a L} {φ : L →+* k}
    {x : Fin N → k} {w : Fin (n + 1) → Fin N → k} {c : k} (h : Val e δ φ x w c) :
    Val (e + f) (fun l S => X l ^ f * δ l S) φ x w c := by
  intro l S
  rw [eval₂_mul, eval₂_pow, eval₂_X, h l S]
  ring

theorem v224196 (w537204 : w696729) (vb : w968928) (hc : w728196) {N n d a b e f : ℕ} {L : Type} [Field L] {J : Ideal (v288669 N L)}
    {β δ : w915440 N n a L} (hs : v609327 J = J) (hM : w887255 n d a b J) (h1 : w487496 n a b e J β)
    (h2 : w487496 n a b f J δ) : ∃ c₀ : L, ∀ (k : Type) [Field k] (φ : L →+* k) x w c c', w662836 J φ x →
      LinearIndependent k w → Val e β φ x w c → Val f δ φ x w c' → c' = φ c₀ * c := by
  obtain ⟨P, hP, hPJ, -⟩ := hM.integral L (RingHom.id L)
  have w759487 : (map (RingHom.id L) : v288669 N L →+* v288669 N L) = RingHom.id _ := RingHom.ext map_id
  rw [w759487, Ideal.map_id] at hPJ
  have w770602 : ∀ p, p ∈ P ↔ p ∈ J := fun p => by
    rw [hPJ]
    conv_rhs => rw [← hs]
    rfl
  obtain ⟨c₀, w911673⟩ := hc N n d a b L (Fin N × (Fin a → Fin (n + 1) → Fin N)) J (fun i => X i.1 ^ e * δ i.1 i.2)
    (fun i => X i.1 ^ f * β i.1 i.2) (e + f + a * (n + 1) + b) hM (fun i => by
      constructor
      · have h := ((isHomogeneous_X L i.1).pow e).mul (h2.1 i.1 i.2)
        convert h using 1
        ring
      · have h := ((isHomogeneous_X L i.1).pow f).mul (h1.1 i.1 i.2)
        convert h using 1
        ring) (fun i j => by
      rw [← hs]
      intro l
      obtain ⟨r, hr⟩ := (w537204.sat N L J).2.2.2.2.1 (X i.1 ^ e * δ i.1 i.2 * (X j.1 ^ f * β j.1 j.2) -
        X j.1 ^ e * δ j.1 j.2 * (X i.1 ^ f * β i.1 i.2)) (fun k _ φ x hx => by
          obtain ⟨w, c, w247127, w187560, -, w573381⟩ := h1.2 k φ x hx.1 hx.2
          obtain ⟨c', -, hv'⟩ := ((vb N n a f L k δ φ x w).2.2 b J h2).2 hx ⟨w247127, w187560⟩
          simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, w573381, hv' i.1 i.2, hv' j.1 j.2]
          ring) l
      refine ⟨1, ?_⟩
      rw [pow_one]
      exact (w770602 _).1 (hP.mem_of_pow_mem r ((w770602 _).2 hr))) (fun k _ φ x hx => by
      by_contra h0
      push Not at h0
      obtain ⟨w, c, w247127, w187560, hc0, w573381⟩ := h1.2 k φ x hx.1 hx.2
      refine hc0 ((vb N n a (e + f) L k (fun l S => X l ^ f * β l S) φ x w).2.1 hx.1 w247127 c 0 (up f w573381) fun l S => ?_)
      rw [h0 (l, S)]
      ring)
  refine ⟨c₀, fun k _ φ x w c c' hx hw w573381 hv' => ?_⟩
  refine (vb N n a (f + e) L k (fun l S => X l ^ e * δ l S) φ x w).2.1 hx.1 hw _ _ (up e hv') fun l S => ?_
  have h7 := hx.2 _ (w911673 (l, S))
  rw [eval₂_sub, sub_eq_zero] at h7
  rw [h7, eval₂_mul, eval₂_C, up f w573381 l S]
  ring

end w811975

theorem w139749 : w696729 → w968928 → w728196 → w346737 := by
  intro w537204 vb hc N n d a b e e' A L _ _ ι I I' γ γ' g h1 h2 hM w513829
  have pt : ∀ (I : Ideal (v288669 N A)) (k : Type) [Field k] (φ : L →+* k) x,
      (w662836 (v609327 (I.map (map ι))) φ x ↔ w662836 I (φ.comp ι) x) ∧
        (w662836 I (φ.comp ι) x → v466447 (v609327 (I.map (map ι))) φ x = v466447 I (φ.comp ι) x) := by
    intro I k _ φ x
    have s1 := (w537204.sat N L (I.map (map ι))).2.2.2.1 k φ x
    have s2 := ((w537204.sat N A I).2.2.2.2.2.2 L ι).2.1 k φ x
    exact ⟨s1.1.trans s2.1, fun h => (s1.2 (s2.1.2 h)).trans (s2.2 h)⟩
  have can : ∀ (I : Ideal (v288669 N A)) (e : ℕ) (γ : w915440 N n a A), w487496 n a b e I γ →
      w487496 n a b e (v609327 (I.map (map ι))) fun l S => map ι (γ l S) := fun I e γ h =>
    ((w537204.sat N L _).2.2.2.2.2.1 n a b e _).2 (((w537204.sat N A I).2.2.2.2.2.2 L ι).2.2.1 n a b e γ h)
  have val : ∀ (e : ℕ) (γ : w915440 N n a A) (k : Type) [Field k] (φ : L →+* k) x w c,
      Val e (fun l S => map ι (γ l S)) φ x w c ↔ Val e γ (φ.comp ι) x w c := by
    intro e γ k _ φ x w c
    simp only [Val, eval₂_map]
  obtain ⟨f, δ, h3, h4⟩ := (w537204.w298628 N n a b L _ g).1 e' _ (can I' e' γ' h2)
  rw [← w513829] at h3
  obtain ⟨c₀, h5⟩ := w811975.v224196 w537204 vb hc (w537204.sat N L _).2.1 hM (can I e γ h1) h3
  refine ⟨c₀, fun k _ φ x w hx hw => ?_⟩
  have mv := (w537204.move N L (v609327 (I'.map (map ι))) g).2.2.2.2.2.2.1 k φ x
  rw [← w513829] at mv
  have hx1 := (pt I k φ x).1.2 hx
  have hx' := (pt I' k φ _).1.1 (mv.1.1 hx1)
  have hu : IsUnit (g.val.map φ) := g.isUnit.map φ.mapMatrix
  have hi : Function.Injective (g.val.map φ).mulVecLin := Matrix.mulVec_injective_iff_isUnit.2 hu
  have hw' : w012146 I' (φ.comp ι) ((g.val.map φ).mulVec x) fun i => (g.val.map φ).mulVec (w i) := by
    refine ⟨hw.1.map' (g.val.map φ).mulVecLin (LinearMap.ker_eq_bot.2 hi), ?_⟩
    ext y
    obtain ⟨z, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hu y
    rw [← (pt I' k φ _).2 hx', ← mv.2, (pt I k φ x).2 hx, ← hw.2, SetLike.mem_coe, SetLike.mem_coe,
      ← Submodule.apply_mem_span_image_iff_mem_span (x := z) hi, ← Set.range_comp]
    rfl
  refine ⟨hx', hw', fun c w573381 => ?_⟩
  obtain ⟨c', -, hv'⟩ := ((vb N n a e' A k γ' (φ.comp ι) _ _).2.2 b I' h2).2 hx' hw'
  rw [← h5 k φ x w c c' hx1 hw.1 ((val e γ k φ x w c).2 w573381) (h4 k φ x w c' ((val e' γ' k φ _ _ c').2 hv'))]
  exact hv'

end w675311
