import P.M37597
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
open v011509 (v174850 w189449 w112899 w682062)
open IsLocalRing PowerSeries
variable {Λ : v574918 l}

theorem w161820.w476237 (γ : w161820 H R) {t u : w427199 n R} (ht : t ∈ T H ⊤) (hu : u ∈ w938593 H Λ ⊤ 1) :
    t * u ∈ w624951 H R (w915899 (l := l) 1) ∧ ∃ b ∈ w624951 H R (w915899 (l := l) 1), t * u * b = 1 :=
  let ⟨_, a, b, _⟩ := w296321 ht; let ⟨_, c, d, _⟩ := γ.w340419 hu
  ⟨mul_mem (w424003 _ ht) (γ.w387128 (fun _ _ e => e.2.le) hu), _, mul_mem (γ.w387128 (fun _ _ e => e.2.le) c) (w424003 _ a), v011509.w962140 b d⟩
theorem v817012 {A B : Type} [CommRing A] [CommRing B] (φ : R →+* A) (ψ : A →+* B) (g : w427199 n R) :
    ψ.mapMatrix (φ.mapMatrix g) = (ψ.comp φ).mapMatrix g := rfl
variable (H Λ R) in
def w503306 : Prop := (∀ t₀ ∈ T H (⊤ : Subring R⟦X⟧), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring R⟦X⟧), w095252 (.span {X}) g t₀ → ∃ k ∈ G H Λ (⊤ : Subring R⟦X⟧), ∃ t ∈ T H (⊤ : Subring R⟦X⟧),
      w095252 (.span {X}) k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : w295602 _ R⟦X⟧, w111766 H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L R⟦X⟧ y₀ i i)) → (∀ i, (y - y₀) i ∈ Ideal.span {(X : R⟦X⟧)}) →
    ∃ k ∈ H.K (⊤ : Subring R⟦X⟧), w095252 (.span {X}) k 1 ∧ w111766 H (k *ᵥ y)
theorem w735034 (reg : w672629) (σ : Std H) : ∃ c, 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    w753623 H k ∧ w112899 H k ∧ ∀ Λ, w503306 H k Λ :=
  let ⟨c, a, b⟩ := σ.w858857; let ⟨d, _, e⟩ := reg n l H σ
  ⟨c + d, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (v011509.w035940 (v011509.w414567 (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
variable {k : Type} [Field k] (γ : w753623 H k) (δ : w112899 H k)
include γ δ
theorem w753623.w156714 {t t' h : w427199 n k} (ht : t ∈ T H ⊤) (ht' : t' ∈ T H ⊤) (hh : h ∈ G H Λ ⊤) (e : h * t = t' * h) :
    ∃ s ∈ w219913 H k Λ, s * t = t' * s := by
  obtain ⟨u, u1, s, s1, v, v1, rfl⟩ := γ.w530282 (v011509.w546576 γ.w739279) (v011509.w546576 γ.w739279) hh
  obtain ⟨y, w223984, y2⟩ := v011509.w793776 ht' u1
  obtain ⟨u', w780697, -, w991243⟩ := γ.w340419 u1
  obtain ⟨v', v2, v3, -⟩ := γ.w340419 v1
  obtain ⟨r, r1, r2, w080042⟩ := w296321 ht
  obtain ⟨z, w617143, w020316⟩ := v011509.w793776 r1 v1
  obtain ⟨a, w, b, -⟩ := mul_mem (w953656 ht') s1
  obtain ⟨a', w', b', -⟩ := mul_mem s1 (w953656 ht)
  refine ⟨s, s1, (δ.w118672 (γ.w484050 a).1 (by simpa only [map_zero] using b.w133764 0) a' b' (mul_mem w780697 w223984) (mul_mem w617143 v2) ?_).symm⟩
  rw [mul_assoc u', ← mul_assoc y, ← y2, ← mul_one (t' * u * s), ← v3, ← mul_assoc _ v, mul_assoc t', mul_assoc t', ← e, ← mul_one z, ← w080042,
    ← mul_assoc z, ← w020316]
  simp only [mul_assoc, ← mul_assoc u', ← mul_assoc t r, w991243, r2, one_mul]
variable [IsAlgClosed k] (w510753 : w503306 H k Λ)
include w510753
theorem w753623.w215411 (y : w295602 n k) : ∃ g ∈ G H ⊤ (⊤ : Subring k), g *ᵥ y ∈ w617979 H k (w915899 (l := l) 1) := by
  obtain ⟨h, d, hd, h0, d1, -⟩ := γ.v675756
  obtain ⟨F, _, ι, O, B, j, c, s, p1, p2, w042049, w182631, -⟩ := v899362 k
  have w682313 : ∀ a, (c a).1 = C a := RingHom.congr_fun p2
  obtain ⟨a, a1, -, a2⟩ := w510753.2 (C ∘ h) (B.subtype ∘ fun i => c (h i) + s * c (y i - h i)) (v525775 (C : k →+* k⟦X⟧) h0)
    (fun i f => by simpa [← w600122, hd] using (d1 i f).map (C : k →+* k⟦X⟧)) fun i => Ideal.mem_span_singleton.2 ⟨C (y i - h i), by simp [w042049, w682313]⟩
  have t2 := (γ.map (C : k →+* k⟦X⟧)).two
  obtain ⟨u, u1, t, t1, b, w747348, w583709⟩ := w942703 (δ.map (j.comp c)) (w558780 ι t2 ((w749008 t2).le a1))
  have q := v525775 (residue O) (w724969 O.subtype O.subtype_injective (y := b *ᵥ (j ∘ fun i => c (h i) + s * c (y i - h i))) (S := w915899 (l := l) 1) (by
    rw [← w026011, w583709, ← mulVec_mulVec, ← Function.comp_assoc, ← RingHom.coe_comp, p1, RingHom.coe_comp, Function.comp_assoc, w026011]
    exact w294660 (((δ.map (j.comp c)).map O.subtype).w476237 t1 u1).1.2 (v525775 (S := {0}) _ a2) (by rintro v a _ rfl; rwa [add_zero])))
  rw [← w026011, show residue O ∘ j ∘ _ = (residue O).comp (j.comp c) ∘ y from funext fun i => by simp [w182631]] at q
  obtain ⟨A, c', χ, e1, e2, -, g, g1, g2⟩ := spec ((residue O).comp (j.comp c)) γ.two (w558780 (residue O) (δ.map (j.comp c)).two w747348) 0
  rw [g2, ← e1, RingHom.coe_comp, Function.comp_assoc, w026011] at q
  have := v525775 χ (w724969 _ A.subtype_injective q)
  rw [← w026011, ← Function.comp_assoc, ← RingHom.coe_comp, e2] at this
  exact ⟨_, w558780 χ (γ.map c').two g1, this⟩
theorem w753623.w546642 {g : w427199 n k} (hg : g ∈ G H Λ ⊤) : ∃ h ∈ G H Λ (⊤ : Subring k), w924499 H h g := by
  classical
  obtain ⟨M, hM⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ 1).natAbs
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (insert 0 (Polynomial.nthRootsFinset M.factorial (1 : k)))
  rw [Finset.mem_insert, not_or, Polynomial.mem_nthRootsFinset M.factorial_pos] at hz
  obtain ⟨t₀, w617143, w020316⟩ : ∃ t₀ ∈ T H (⊤ : Subring k), ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1) :=
    ⟨_, v011509.w821735 1 (Units.mk0 z hz.1), fun i a b => (sub_ne_zero.2 fun e => hz.2 (by
      obtain ⟨f, hf⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (v011509.w546576 γ.w739279 i a b)) (hM i)))
      rw [← _root_.zpow_natCast, hf, _root_.zpow_mul, show z ^ (H.wt i ⬝ᵥ 1) = 1 by simpa [w555103.w857491] using e, _root_.one_zpow])).isUnit⟩
  obtain ⟨t', w209388, -, w574720⟩ := w296321 w617143
  obtain ⟨F, _, ι, O, B, j, c, s, p1, p2, w042049, w182631, w682313⟩ := v899362 k
  have δ' := δ.map (j.comp c)
  obtain ⟨p, a1, a2, a3⟩ := w001440 c (constantCoeff.comp B.subtype) ((residue O).comp j) (s := s) (by simp [w042049]) w182631 w682313 γ.two (mul_mem hg (w202949 w209388))
  obtain ⟨a, w560602, t, w531508, -, w142267⟩ := w510753.1 _ (w517156 (C : k →+* k⟦X⟧) w617143) (fun i a b => by simpa using (w020316 i a b).map (C : k →+* k⟦X⟧)) _
    (w558780 B.subtype (γ.map c).two (mul_mem a1 (w202949 (w517156 c w617143)))) fun a b => Ideal.mem_span_singleton.2 (X_dvd_iff.2
      (congrFun₂ (show (constantCoeff : k⟦X⟧ →+* k).mapMatrix (B.subtype.mapMatrix (p * c.mapMatrix t₀) - (C : k →+* k⟦X⟧).mapMatrix t₀) = 0 by
        rw [map_sub, map_mul, map_mul, v817012 _ _ p, a2, one_mul, v817012 c, p2, sub_self]) a b))
  obtain ⟨a', -, a7, -⟩ := (γ.map (C : k →+* k⟦X⟧)).w086024 w560602
  obtain ⟨u, u1, r, r1, b, w747348, w583709⟩ := w942703 δ' (w558780 ι (γ.map (C : k →+* k⟦X⟧)).two w560602)
  obtain ⟨f1, f, f2, w207706⟩ := (δ'.map O.subtype).w476237 r1 u1
  have q := (w924499.v663963 O.subtype (g := j.mapMatrix (p * c.mapMatrix t₀)) O.subtype_injective (δ'.w086024 w747348).choose_spec.2.1
    ⟨_, w583709 ▸ v011509.w962140 w207706 (by rw [← map_mul, a7, map_one]), by
      rw [w583709, v817012 j, p1, ← v817012 _ ι, mul_assoc (r * u), mul_assoc (r * u), ← mul_assoc _ _ f, ← map_mul, ← map_mul, w142267, mul_assoc t, a7, mul_one]
      exact (mul_mem f1 (mul_mem (w424003 _ (w517156 _ w531508)) f2)).2⟩).map (residue O)
  rw [v817012 j, map_mul, a3, v817012 c, ← map_mul, mul_assoc, w574720, mul_one] at q
  obtain ⟨A, c', χ, e1, e2, -, h, h1, h2⟩ := spec (((residue O).comp j).comp c) γ.two (w558780 (residue O) δ'.two w747348) 0
  rw [h2, ← e1, ← v817012 c'] at q
  have := (q.v663963 _ A.subtype_injective ((γ.map c').w086024 h1).choose_spec.2.1).map χ
  rw [v817012 c', e2] at this
  exact ⟨_, w558780 χ (γ.map c').two h1, this⟩
theorem w753623.w089991 {g : w427199 n k} (hg : g ∈ G H Λ ⊤) :
    ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H ⊤, ∃ u ∈ w938593 H Λ ⊤ 1, h * g = t * u * h ∧ t * u = u * t := by
  obtain ⟨h, h1, _, h2, h3⟩ := γ.w546642 δ w510753 hg
  obtain ⟨h', h4, h5, w911673⟩ := γ.w086024 h1
  obtain rfl := right_inv_eq_right_inv h5 h2
  obtain ⟨t, t1, u, u1, e⟩ := γ.w389817 δ (mul_mem (mul_mem h1 hg) h4) h3
  obtain ⟨v, v1, u', w780697, f, c⟩ := γ.w975872 t1 u1
  exact ⟨_, mul_mem (w828747 v1) h1, t, t1, u', w780697, by rw [← mul_assoc _ v h, ← f, ← e]; simp only [mul_assoc, w911673, mul_one], c⟩
theorem w753623.w033705 {y : w295602 n k} (hy : Module.End.IsSemisimple (toLin' (ad H.L k y))) : ∃ g ∈ G H ⊤ (⊤ : Subring k), g *ᵥ y ∈ w617979 H k {0} := by
  obtain ⟨g, g1, g2⟩ := γ.w215411 δ w510753 y
  obtain ⟨p, p1, p2⟩ := w874805 (v011509.w546576 γ.w739279) g2
  obtain ⟨d, hd, d0⟩ : ∃ d, ad H.L k p = diagonal d ∧ ∀ a, H.wt a = 0 → d a = 0 :=
    let ⟨t, ht⟩ := γ.w739279.w605435 p1; ⟨_, ht, fun a e => by simp [e, dotProduct]⟩
  obtain ⟨u, u1, z, w617143, w020316, e⟩ := γ.w225992 (Λ := ⊤) (ρ := 1) hd p1 fun a f => p2 a fun b => f ⟨trivial, b⟩
  have s1 := mul_mem (w828747 u1) g1
  rw [mulVec_mulVec] at e
  generalize u * g = s at s1 e
  obtain ⟨s', -, s2, w624511⟩ := γ.w086024 s1
  have m := (γ.w484050 s1).1
  obtain ⟨h, d', hd', h0, d1, -⟩ := γ.v675756
  have w450000 : ∀ {v}, (∀ a, d a ≠ 0 → v a = 0) → ad H.L k p *ᵥ v = 0 := fun a => funext fun b => by
    rw [hd, mulVec_diagonal]; exact mul_eq_zero.2 ((em _).imp_right (a b))
  have cm := w343292 (L := H.L) p z
  rw [w450000 fun a b => w020316 a b.isUnit, w611040, eq_comm, sub_eq_zero] at cm
  have : ∀ i : ℕ, ad H.L k p *ᵥ ad H.L k z ^ i *ᵥ h = 0 ∧ s *ᵥ ad H.L k y ^ i *ᵥ s' *ᵥ h = ad H.L k z ^ i *ᵥ h := fun i => by
    induction i with
    | zero => exact ⟨by rw [pow_zero, one_mulVec]; exact w450000 fun a b => h0 a (mt (d0 a) b), by simp [s2]⟩
    | succ i ih =>
      simp only [pow_succ', ← mulVec_mulVec]
      exact ⟨by rw [mulVec_mulVec, cm, ← mulVec_mulVec, ih.1, mulVec_zero], by rw [m.w059037, e, ih.2, w512220, add_mulVec, ih.1, zero_add]⟩
  obtain ⟨i, hi⟩ := w512409 (ρ := 1) (w257354 fun a b => w617143 a fun c => b c.2)
  have q := Module.End.mem_eigenspace_iff.1 ((hy.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace 0).le
    ((Module.End.mem_maxGenEigenspace _ 0 (s' *ᵥ h)).2 ⟨i, by
      rw [zero_smul, sub_zero, ← toLin'_pow, toLin'_apply, ← one_mulVec (_ *ᵥ _), ← w624511, ← mulVec_mulVec, (this i).2, hi, zero_mulVec, mulVec_zero]⟩))
  have q' := (this 1).2
  rw [pow_one, pow_one, ← toLin'_apply (ad H.L k y), q, zero_smul, mulVec_zero, w605519, hd', zero_eq_neg] at q'
  exact ⟨s, s1, e ▸ add_mem p1 fun a b => (d1 a b).mul_right_eq_zero.1 ((mulVec_diagonal _ _ a).symm.trans (congrFun q' a))⟩
omit γ δ w510753
theorem w082310 (reg : w672629) : w744042 := fun n l H σ => by
  obtain ⟨c, c0, hc⟩ := w735034 reg σ
  refine ⟨c, c0, fun Λ k _ _ ok => ?_⟩
  obtain ⟨γ, δ, w510753⟩ := hc c le_rfl k ok.unit'
  exact ⟨fun g => γ.w089991 δ (w510753 Λ), fun y h => w749008 γ.two ▸ γ.w033705 δ (w510753 Λ) h,
    fun t a t' b h c e => (γ.w156714 δ a b c e).imp fun s f => ⟨γ.w577893 f.1, f.2⟩⟩

end w581521.w476069
