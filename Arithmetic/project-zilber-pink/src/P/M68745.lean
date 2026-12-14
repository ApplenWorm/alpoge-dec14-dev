import P.M35993
import P.M72650
import P.M51859
import P.M76347
import P.M07660
import P.M75895

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix Polynomial w476069
open w293723 (w875043)
section
variable {n : ℕ} {Lt : w148367 n} {F : Type} [Field F] [CharZero F]
theorem w198761 {h : w295602 n F} (z : ∃ t : Finset ℤ, aeval (ad Lt F h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) (N : Submodule F (w295602 n F))
    (k : ∀ (i : ℤ) x, ad Lt F h *ᵥ x = (i : F) • x → x ∈ N) (x : w295602 n F) : x ∈ N := by
  obtain ⟨t, z⟩ := z
  refine w338308.v814383 (L := Lt) (s := t) (O := {h}) (fun a m => ?_) (fun a m b m' => ?_) N
    (fun χ x w => k _ x (w h (Finset.mem_singleton_self h))) x
  · rw [Finset.mem_singleton.1 m, w338308.w779882, ← z, ← aeval_map_algebraMap F _ (∏ i ∈ t, (X - C i : ℤ[X])), Lagrange.nodal_eq,
      Polynomial.map_prod]
    simp
  · rw [Finset.mem_singleton.1 m, Finset.mem_singleton.1 m', L.w567354]
    simp
theorem w306400 {h : w295602 n F} (z : ∃ t : Finset ℤ, aeval (ad Lt F h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) {A B : w427199 n F}
    (k : ∀ (i : ℤ) x, ad Lt F h *ᵥ x = (i : F) • x → A *ᵥ x = B *ᵥ x) : A = B :=
  mulVec_injective (funext (w198761 z (LinearMap.eqLocus A.mulVecLin B.mulVecLin) k))
theorem w338237 (u : (w825663 Lt ℚ).det ≠ 0) {y : w427199 n F} (a : Lie.v298013 Lt y) {z : w295602 n F} (c : Commute y (ad Lt F z)) : y *ᵥ z = z :=
  sub_eq_zero.1 (w473444.w737859 (w967421 u) (by rw [L.w550753, a.1.mul_right_cancel ((a.2 z).symm.trans c.eq), sub_self]))
theorem w768327 {E y : w427199 n F} (d : Fin n → ℤ) (h : (diagonal fun a => (d a : F)) * E - E * (diagonal fun a => (d a : F)) = (2 : F) • E)
    (A : ∀ x (k : ℤ), k < 0 → Commute x E → (diagonal fun a => (d a : F)) * x - x * (diagonal fun a => (d a : F)) = (k : F) • x → x = 0)
    (c : Commute y E) (a b) (lt : d a < d b) : y a b = 0 := by
  have h1 : ∀ a b, E a b = 0 ∨ d a = d b + 2 := fun a b => or_iff_not_imp_left.2 fun z => by
    have := congrFun (congrFun h a) b
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_comm (E a b), ← sub_mul] at this
    exact_mod_cast eq_add_of_sub_eq' (mul_right_cancel₀ z this)
  have := A (.of fun i j => if d i - d j = d a - d b then y i j else 0) _ (sub_neg.2 lt) (Matrix.ext fun i j => by
    have e := congrFun (congrFun c.eq i) j
    simp only [Matrix.mul_apply, of_apply] at e ⊢
    by_cases f : d i - d j = d a - d b + 2
    · refine (Finset.sum_congr rfl fun l _ => ?_).trans (e.trans (Finset.sum_congr rfl fun l _ => ?_))
      · exact (h1 l j).elim (fun z => by simp [z]) fun z => by rw [if_pos (by omega)]
      · exact (h1 i l).elim (fun z => by simp [z]) fun z => by rw [if_pos (by omega)]
    · refine (Finset.sum_eq_zero fun l _ => ?_).trans (Finset.sum_eq_zero fun l _ => ?_).symm
      · exact (h1 l j).elim (fun z => by simp [z]) fun z => by rw [if_neg (by omega), zero_mul]
      · exact (h1 i l).elim (fun z => by simp [z]) fun z => by rw [if_neg (by omega), mul_zero]) (Matrix.ext fun i j => by
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply]
    split_ifs with f
    · rw [← f, Int.cast_sub, smul_eq_mul]
      ring
    · simp)
  simpa using congrFun (congrFun this a) b
theorem w528742 (A : Subring F) {m : ℕ} (h0 : m ≠ 0) (h : (m : F)⁻¹ ∈ A) : IsUnit (m : A) :=
  IsUnit.of_mul_eq_one ⟨_, h⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 h0)))
omit [CharZero F] in
theorem w656456 {F' : Type} [Field F'] (f : F →+* F') {g : w427199 n F} (h : Lie.v298013 Lt (g.map f)) : Lie.v298013 Lt g := by
  have e : ∀ x, (ad Lt F x).map f = ad Lt F' (f ∘ x) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
  refine ⟨(isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ((isUnit_iff_isUnit_det _).1 h.1).ne_zero ?_),
    fun x => Matrix.map_injective f.injective ?_⟩
  · exact (f.map_det g).symm.trans (by rw [z, map_zero])
  · simp only [Matrix.map_mul, e, show f ∘ (g *ᵥ x) = g.map f *ᵥ f ∘ x from funext (RingHom.map_mulVec f g _)]
    exact h.2 _
omit [CharZero F] in
theorem w744042.map {F' : Type} [Field F'] (f : F →+* F') {g : w427199 n F} (h : w744042 g) : w744042 (g.map f) := by
  refine (Separable.map (f := f) h).of_dvd (minpoly.dvd _ _ ?_)
  rw [show g.map f = f.mapMatrix g from rfl, ← map_aeval_eq_aeval_map (RingHom.ext fun a => (diagonal_map (map_zero f)).symm),
    minpoly.aeval, map_zero]
variable {l : ℕ} {H : w692049.w555103 n l} {Λ : w476069.v574918 l} {μ ν ρ : Fin l → ℤ} {O : ValuationSubring F} {ϖ : Fˣ} {g : w427199 n F}
omit [CharZero F] in
theorem w361423 (d : Fin n → F) : w925180 H ν (diagonal d) := w801746.2 (blockTriangular_diagonal d)
theorem w680675 (σ : Std H) {A : Subring F} (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ ν) (h : g ∈ w938593 H Λ A ρ) : w925180 H ν g :=
  fun i j a => ((w951185 σ F).w387128 (C := ⟨⟨{v | 0 ≤ v ⬝ᵥ ν}, fun {x y} (a : 0 ≤ x ⬝ᵥ ν) (b : 0 ≤ y ⬝ᵥ ν) =>
    show 0 ≤ (x + y) ⬝ᵥ ν by rw [add_dotProduct]; exact add_nonneg a b⟩,
    (zero_dotProduct ν).ge⟩) (fun i _ b => r i b.2) h).2 i j fun b => a.not_ge (sub_nonneg.1 (LE.le.trans_eq b (sub_dotProduct _ _ ν)))
theorem w004011 (δ : v011509.w112899 H O.toSubring) (a : Lie.v298013 H.L g) (w131407 : ¬ w744042 g) : ∃ k ∈ G H ⊤ O.toSubring, ∃ ν, ∃ z ≠ 0,
    (∀ y, Commute y g → w925180 H ν (k * y * k⁻¹)) ∧ (∀ i, (k *ᵥ z) i ≠ 0 → 0 < H.wt i ⬝ᵥ ν) ∧
    ∀ y, Lie.v298013 H.L y → Commute y g → y *ᵥ z = z := by
  have σ := δ.w739279
  have u := (w951185 σ ℚ).w825663.ne_zero
  obtain ⟨s, z, h, w630743, w367541, -, -, -, -, w030712, w437510, w908106⟩ := w642910 u a
  obtain ⟨_, -, nil⟩ := w336384 _ _ H σ
  obtain ⟨k, w456038, ν, w475049⟩ := nil ⊤ F h (eq_top_iff.2 fun x _ => w198761 w630743 _ (fun i x b =>
    Submodule.mem_iSup_of_mem i (Module.End.mem_eigenspace_iff.2 b)) x)
  rw [w749008 two_ne_zero.isUnit] at w456038
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine ν
  obtain ⟨v, v1, t, t1, k₀, w303567, e⟩ := δ.w451289 (fun a b _ => r1 a b) w456038
  obtain ⟨-, w674330, w399631⟩ := w790433 σ w456038
  have hm := ((w951185 σ F).w667625 w456038).2
  have f : w925180 H ν (v * t) := (w680675 σ r2 v1).mul (let ⟨d, b⟩ := w358790 t1; b ▸ w361423 d)
  have w145165 : IsUnit (v * t) := isUnit_of_mul_isUnit_left (e ▸ w493476 σ w456038)
  have e0 : k₀ = (v * t)⁻¹ * k := by rw [e, ← Matrix.mul_assoc, (w393052 w145165).2, Matrix.one_mul]
  have e1 : ad H.L F (k *ᵥ h) *ᵥ k *ᵥ z = (2 : F) • k *ᵥ z := by rw [← L.w954675.w059037 hm, w367541, mulVec_smul]
  have e2 : ∀ x, w391106 w399631 w674330 (ad H.L F (k *ᵥ x)) = ad H.L F x := fun x => by
    rw [show w391106 w399631 w674330 _ = k⁻¹ * _ * k from rfl, Matrix.mul_assoc, ← hm, ← Matrix.mul_assoc, w399631, Matrix.one_mul]
  refine ⟨k₀, w303567, ν, z, mt w030712 w131407, fun y c => ?_, fun i b => ?_, fun y b c => w338237 u b (w437510 y c)⟩
  · rw [show k₀⁻¹ = k⁻¹ * (v * t) from inv_eq_left_inv (by rw [Matrix.mul_assoc, ← e, w399631]), e0, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ k, Matrix.mul_assoc _ _ k⁻¹]
    refine ((f.v308409 w145165).mul (w768327 (E := ad H.L F (k *ᵥ z)) _ (by rw [← w475049, ← L.w343292, e1, L.w758509]) (fun x c c0 b d => ?_)
      (L.w954675.w819044 hm w674330 z ▸ (w437510 y c).map (w391106 w674330 w399631)))).mul f
    have := w908106 (w391106 w399631 w674330 x) c c0 (e2 z ▸ b.map _) (by
      rw [← e2 h, ← map_mul, ← map_mul, ← map_sub, w475049, d, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul])
    rw [← Matrix.one_mul x, ← Matrix.mul_one (1 * x), ← w674330, Matrix.mul_assoc k, ← Matrix.mul_assoc _ k, Matrix.mul_assoc k,
      show k⁻¹ * x * k = 0 from this, Matrix.mul_zero, Matrix.zero_mul]
  · rw [e0, ← mulVec_mulVec, mulVec, dotProduct] at b
    obtain ⟨j, -, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero b
    have := congrFun e1 j
    rw [w475049, mulVec_diagonal] at this
    have h2 : H.wt j ⬝ᵥ ν = 2 := by exact_mod_cast mul_right_cancel₀ (right_ne_zero_of_mul b) this
    have := mt (f.v308409 w145165 i j) (left_ne_zero_of_mul b)
    omega
theorem w890122 (δ : v011509.w112899 H O.toSubring) (h : ϖ.1 ∈ O.toSubring) (a : g ∈ G H Λ O.toSubring) (f : w925180 H ν g) :
    H.w857491 ν ϖ * g * H.w857491 (-ν) ϖ ∈ G H Λ O.toSubring := δ.int
  (mul_mem (mul_mem (w202949 (v011509.w821735 _ _)) (w665324 le_rfl le_top a)) (w202949 (v011509.w821735 _ _))) fun i j => by
    rw [w692049.w555103.w857491, w692049.w555103.w857491, mul_diagonal, diagonal_mul]
    by_cases b : H.wt i ⬝ᵥ ν < H.wt j ⬝ᵥ ν
    · rw [f i j b, mul_zero, zero_mul]
      exact zero_mem _
    · rw [mul_right_comm, ← Units.val_mul, ← _root_.zpow_add]
      exact mul_mem (v011509.w910959 h (by rw [dotProduct_neg]; omega)) (w740360 δ.two a i j)
theorem w710985 {A : Subring F} [IsLocalRing A] (γ : w753623 H A) (δ : v011509.w112899 H A) (h : ϖ.1 ∈ A)
    (hm : ∀ a ∈ IsLocalRing.maximalIdeal A, ϖ⁻¹.1 * a.1 ∈ A) (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (ν) (hg : w875043 H Λ A ϖ μ g) :
    ∃ μ', w476069.w773707 H Λ μ μ' ∧ ∃ k ∈ G H Λ A, w925180 H ν k ∧ ∃ k' ∈ G H Λ A, g = k * H.w857491 μ' ϖ * k' := by
  obtain ⟨_, w450000, k', w475049, rfl⟩ := hg
  obtain ⟨k, w456038, rfl⟩ := v011509.w036939 γ.two w450000
  obtain ⟨ρ, r1, r2, -⟩ := γ.w739279.refine ν
  obtain ⟨η, e1, e2, -⟩ := γ.w739279.refine (-μ)
  obtain ⟨u, u1, s, ⟨s1, w, s2, w624511⟩, y, w223984, v, v1, y2, rfl⟩ := γ.w716071 δ (fun a b _ => r1 a b) (fun a b _ => e1 a b) w456038
  obtain ⟨μ', hμ⟩ := v011509.v757872 w μ
  obtain ⟨-, z, w617143, w020316⟩ := w166664.1 (mul_mem (Submonoid.mem_comap.1 (γ.v569334 δ (IsLocalRing.residue A) (M := (w990568 H μ Λ A ϖ).comap A.subtype.mapMatrix)
    (fun i a b c d => Submonoid.mem_comap.2 (w124579 A.subtype γ.two i c ▸ w988508 a b c.2 (by
      have := mul_mem (v011509.w910959 h (sub_nonneg.2 (m i))) (hm c ((IsLocalRing.residue_eq_zero_iff c).1 d))
      rwa [← mul_assoc, ← Units.val_mul, ← _root_.zpow_sub_one, sub_sub_cancel_left] at this)))
    (fun t a _ => w647682 (v011509.w498036 γ.two (w202949 a))) w223984 y2)) (w250710 h e2 (v011509.w459426 γ.two v1)))
  refine ⟨μ', ⟨_, w624511, hμ⟩, _, w828747 (v011509.w459426 γ.two u1), w680675 γ.w739279 r2 (v011509.w459426 γ.two u1), _,
    mul_mem (mul_mem (v011509.w498036 γ.two s1) w617143) w475049, ?_⟩
  rw [mul_assoc (u * s), map_mul, map_mul, map_mul, mul_assoc (_ * A.subtype.mapMatrix s), w020316, ← mul_assoc, mul_assoc _ _ (H.w857491 μ ϖ),
    (w026570 A.subtype s2).w857491 hμ]
  simp only [mul_assoc]
theorem w736827 (γ : w753623 H O.toSubring) (δ : v011509.w112899 H O.toSubring) (d : v886995 O ϖ) (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1)
    (w : w875043 H Λ O.toSubring ϖ μ g) (f : w925180 H ν g) : w875043 H Λ O.toSubring ϖ μ (H.w857491 ν ϖ * g * H.w857491 (-ν) ϖ) := by
  obtain ⟨-, h, d⟩ := d
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨μ', c, k, w456038, w475049, k', w303567, rfl⟩ := w710985 γ δ h (fun a b => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (d.le b)
    exact (Units.inv_mul_cancel_left ϖ r.1).symm ▸ r.2) m ν w
  obtain ⟨s, s1, s2⟩ := γ.w920689 c
  have f' := w925180.mul (g := H.w857491 (-μ') ϖ) (w361423 _) ((w475049.v308409 (w493476 γ.w739279 w456038)).mul f)
  rw [← Matrix.mul_assoc k⁻¹, ← Matrix.mul_assoc k⁻¹, (w790433 γ.w739279 w456038).2.2, Matrix.one_mul, ← Matrix.mul_assoc, w573136,
    Matrix.one_mul] at f'
  refine ⟨_, mul_mem (w890122 δ h w456038 w475049) s1, _, mul_mem (w790433 γ.w739279 s1).1 (w890122 δ h w303567 f'), ?_⟩
  rw [Matrix.mul_assoc _ s, s2]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc s, (w790433 γ.w739279 s1).2.1, Matrix.one_mul, ← Matrix.mul_assoc _ (H.w857491 μ' ϖ) (H.w857491 ν ϖ * _), w571527,
    ← Matrix.mul_assoc _ (H.w857491 ν ϖ), w571527, neg_add_cancel_comm]
end
theorem Loc.S.v062926 {p n : ℕ} {e : Loc p} {M : w427199 n e.K} (s : e.S M) {w : w295602 n e.K} (h : M *ᵥ w = w) : w = 0 := funext fun i => by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => e.w.V.valuation (w k)) ⟨i, Finset.mem_univ i⟩
  by_contra h0
  have h2 : 0 < e.w.V.valuation (w k) := ((Valuation.pos_iff _).2 fun z => h0 (Subtype.ext z)).trans_le (hk i (Finset.mem_univ _))
  refine (congrArg (fun x : e.K => e.w.V.valuation x) (congrFun h k)).not_lt ?_
  rw [mulVec, dotProduct, AddSubmonoidClass.coe_finset_sum]
  exact Valuation.map_sum_lt _ h2.ne' fun l _ => (e.w.V.valuation.map_mul _ _).trans_lt
    ((mul_le_mul_right (hk l (Finset.mem_univ _)) _).trans_lt (mul_lt_of_lt_one_left h2 (e.v269580.2 (s k l))))
def w142817 : Prop := w225957 fun e _ => ∀ x b j : w427199 e.s.N e.K, x ∈ G e.H ⊤ ⊤ → x.map e.σ = x → b.map e.σ = b → j.map e.σ = j →
  Commute b x → Commute j x → e.w698149 ⊤ e.μ b 1 → j ∈ G e.H ⊤ e.W.toSubring → ¬ w744042 x → ∃ h : ℕ → w427199 e.s.N e.K, ∀ i,
    (h i).map e.σ = h i ∧ e.w698149 ⊤ e.μ b (h i) ∧ e.w660190 (h i) (j * h i) ∧
    ∀ i', i < i' → ∀ g ∈ G e.H ⊤ ⊤, g.map e.σ = g → Commute g x → ¬ e.w660190 (h i) (g * h i')
theorem v088713 (w644784 : w460388) : w142817 := fun s => by
  obtain ⟨c, c0, w858857⟩ := s.hH.1.w858857
  refine ⟨c, c0, fun p e w410163 hc x b j x1 w838305 w583709 w367541 w462446 w030712 w698452 w630743 w131407 => ?_⟩
  subst w410163
  have σ := e.hH.1
  have w269440 := (w644784.2 p e).1
  have hϖ : e.ϖ.1 ∈ e.W.toSubring := w269440.2.1
  let F := RingHom.eqLocusField e.σ.toRingHom (RingHom.id _)
  have up : ∀ y : w427199 e.s.N e.K, y.map e.σ = y → ∃ y₀ : w427199 e.s.N F, y = y₀.map F.subtype := fun y h =>
    ⟨.of fun i j => ⟨y i j, congrFun (congrFun h i) j⟩, rfl⟩
  have cm : ∀ {y y' : w427199 e.s.N F}, Commute (y.map F.subtype) (y'.map F.subtype) → Commute y y' := fun h =>
    Matrix.map_injective F.subtype.injective (Matrix.map_mul.trans (h.eq.trans Matrix.map_mul.symm))
  have u : e.v.ν (c.factorial : ℂ)⁻¹ ≤ 1 := by
    rw [map_inv₀, e.v885041 (e.v.hp.1.coprime_iff_not_dvd.2 (mt e.v.hp.1.dvd_factorial.1 hc.not_ge)).symm, inv_one]
  obtain ⟨γ, δ⟩ := w858857 c le_rfl _ (w528742 e.W.toSubring c.factorial_ne_zero ((e.w285451 _).2 u))
  obtain ⟨x, rfl⟩ := up x w838305
  obtain ⟨k₀, w450000, ν, z, z0, p1, p2, w042049⟩ := w004011 (O := e.W.comap F.subtype) (w858857 c le_rfl _ (w528742
    (e.W.comap F.subtype).toSubring c.factorial_ne_zero
    ((e.w285451 _).2 u))).2 (w656456 _ ((w951185 σ _).w667625 x1)) (mt (w744042.map _) w131407)
  have w456038 : k₀.map F.subtype ∈ G e.H ⊤ e.W.toSubring := w303071 two_ne_zero.isUnit _ (fun _ h => h) w450000
  have w475049 : (k₀.map F.subtype).map e.σ = k₀.map F.subtype := Matrix.ext fun i j => (k₀ i j).2
  have w087246 : ∀ (i : ℕ) y, y.map e.σ = y → Commute y (x.map F.subtype) →
      w925180 e.H ((i : ℤ) • ν) (k₀.map F.subtype * y * (k₀.map F.subtype)⁻¹) := fun i y a b => by
    obtain ⟨y, rfl⟩ := up y a
    rw [← map_inv' (w493476 σ w450000), ← Matrix.map_mul, ← Matrix.map_mul]
    refine fun a a' f => (p1 y (cm b)).map _ a a' ?_
    rw [dotProduct_smul, dotProduct_smul] at f
    exact lt_of_mul_lt_mul_left f i.cast_nonneg
  have w105579 : ∀ i, (k₀.map F.subtype *ᵥ F.subtype ∘ z) i ≠ 0 → 0 < e.H.wt i ⬝ᵥ ν := fun i a => p2 i fun f => a
    ((RingHom.map_mulVec _ _ _ i).symm.trans (by rw [f, map_zero]))
  generalize k₀.map F.subtype = k at w456038 w475049 w087246 w105579
  obtain ⟨i0, w674330, w399631⟩ := w790433 σ w456038
  have w136914 : ∀ ν, k⁻¹ * e.H.w857491 (-ν) e.ϖ * (e.H.w857491 ν e.ϖ * k) = 1 := fun ν => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k, w573136, Matrix.one_mul, w399631]
  have hσ : ∀ ν, (k⁻¹ * e.H.w857491 ν e.ϖ).map e.σ = k⁻¹ * e.H.w857491 ν e.ϖ := fun ν => Matrix.map_mul.trans (congrArg₂ _
    ((map_inv' (w493476 σ w456038) e.σ.toRingHom).trans (congrArg _ w475049)) ((w956639 e.σ.toRingHom ν e.ϖ).trans
      (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))))
  refine ⟨fun i => k⁻¹ * e.H.w857491 (-((i : ℤ) • ν)) e.ϖ, fun i => ⟨hσ _, ⟨mul_mem (w665324 le_rfl le_top i0) (w202949 (v011509.w821735 _ _)), ?_⟩,
    ⟨_, w890122 δ hϖ (mul_mem (mul_mem w456038 w630743) i0) (w087246 i j w367541 w030712), ?_⟩, fun i' lt g g1 g2 w731638 ⟨r, r1, r2⟩ => z0 ?_⟩⟩
  · obtain ⟨-, a, a1, a', a2, f⟩ := w698452
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at f
    have := w736827 (μ := e.μ) γ δ w269440 (fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
      ⟨_, mul_mem w456038 a1, _, mul_mem a2 i0, by rw [f]; simp only [Matrix.mul_assoc]⟩ (w087246 i b w583709 w462446)
    rw [hσ, inv_eq_right_inv (w136914 _)]
    simpa only [Matrix.mul_assoc] using this
  · rw [← Matrix.one_mul (j * _), ← w136914 ((i : ℤ) • ν)]
    simp only [Matrix.mul_assoc]
  · obtain ⟨g, rfl⟩ := up g g2
    have h1 : g.map F.subtype *ᵥ F.subtype ∘ z = F.subtype ∘ z := funext fun a => (RingHom.map_mulVec _ _ _ a).symm.trans
      (by rw [w042049 g (w656456 _ ((w951185 σ _).w667625 g1)) (cm w731638)]; rfl)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
    let d : Fin e.s.N → e.K := fun a => if 0 < e.H.wt a ⬝ᵥ ν then (e.ϖ ^ ((m + 1) * e.H.wt a ⬝ᵥ ν)).1 else 0
    have h2 : diagonal d *ᵥ (e.H.w857491 ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z =
        (e.H.w857491 (((i + m + 1 : ℕ) : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z := funext fun a => by
      simp only [← mulVec_mulVec, w692049.w555103.w857491, mulVec_diagonal, d]
      split_ifs with f
      · rw [← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, dotProduct_smul, dotProduct_smul]
        congr 3
        push_cast
        simp only [smul_eq_mul]
        ring
      · rw [not_not.1 (mt (w105579 a) f), mul_zero, mul_zero, mul_zero]
    have h3 := Loc.S.v062926 (Loc.S.mul (w740360 δ.two r1) (g' := diagonal d) fun a a' => by
      rw [diagonal_apply]
      simp only [d]
      split_ifs with f f'
      · rw [Units.val_zpow_eq_zpow_val, e.hϖ]
        refine lt_of_eq_of_lt (congrArg e.v.ν (map_zpow₀ e.K.subtype _ _)) ?_
        rw [map_zpow₀, map_natCast]
        exact zpow_lt_one₀ (e.v.ν.pos (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)) (e.v269580.1 e.w.lt) (by positivity)
      all_goals simp) (w := (e.H.w857491 ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z) (by
      rw [← mulVec_mulVec, h2, mulVec_mulVec, ← Matrix.one_mul r, ← mul_eq_one_comm.1 (w136914 ((i : ℤ) • ν)), Matrix.mul_assoc _ _ r,
        ← r2, Matrix.mul_assoc, Matrix.mul_assoc (g.map _), w136914, Matrix.mul_one, ← mulVec_mulVec, h1])
    suffices F.subtype ∘ z = 0 from funext fun a => F.subtype.injective (congrFun this a)
    rw [← one_mulVec (_ ∘ z), ← w136914 ((i : ℤ) • ν), ← mulVec_mulVec, h3, mulVec_zero]

end w581521.w380013
