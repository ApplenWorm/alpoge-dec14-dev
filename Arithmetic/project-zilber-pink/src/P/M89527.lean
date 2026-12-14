import P.M96860
import P.M83538
import P.M17284
import P.M36148
import P.M99357
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Matrix Finset w063846 w581521.L Complex
open w933418 (Frame w289150 Over w940399 v159054 v083616)
open w380013 (w579524 w394300 w568236 w664428 w102026 v974137 w925180 w231902 w373940)

variable {D : w063846} {y : w295602 D.n ℝ}
section
variable {s : w933418.v088177} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
def v674267 (s : w933418.v088177) (E : Matrix (Fin s.N) (Fin D.n) ℂ) (y : w295602 D.n ℝ) : w427199 s.N ℂ := ad s.L ℂ (E *ᵥ (I • v337716 y))
theorem w065835 {u v : w295602 s.N ℂ} (h : ∀ a b, (s.w a : ℕ) + s.w b = 2 → u a = 0 ∨ v b = 0) : u ⬝ᵥ w825663 s.L ℂ *ᵥ v = 0 := by
  simp only [dotProduct, mulVec, mul_sum]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  by_cases c : (s.w a : ℕ) + s.w b = 2
  · rcases h a b c with z | z <;> simp [z]
  have : (s.L.c a * s.L.c b).trace = 0 := sum_eq_zero fun i _ => mul_apply.trans (sum_eq_zero fun j _ => by_contra fun z => by
    have := s.w779923 a j i (left_ne_zero_of_mul z)
    have := s.w779923 b i j (right_ne_zero_of_mul z)
    omega)
  simp [w825663, this]
variable (F : Frame s y E)
include F
theorem w020667 (v : w295602 s.N ℂ) : ∃ z, E *ᵥ z = v :=
  (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin) (F.1.trans (by simp))).ge trivial
theorem v745273 {A B : w427199 s.N ℂ} (h : A * E = B * E) : A = B := ext_of_mulVec_single fun i => by
  obtain ⟨z, e⟩ := w020667 F (Pi.single i 1)
  rw [← e, mulVec_mulVec, h, mulVec_mulVec]
theorem v997628 (z : w295602 D.n ℂ) : v674267 s E y *ᵥ E *ᵥ z = E *ᵥ ad D.L ℂ (I • v337716 y) *ᵥ z := by rw [mulVec_mulVec, v674267, ← F.2.1, mulVec_mulVec]
theorem row {a : Fin s.N} (h : s.w a = 0) (z : w295602 D.n ℂ) : (E *ᵥ D.pm y *ᵥ z) a = (E *ᵥ z) a :=
  (dotProduct_mulVec (E a) _ z).trans (congrArg (· ⬝ᵥ z) ((F.2.2.2.2 a).2 h))
variable (hy : y ∈ D.X)
include hy
theorem low {a : Fin s.N} (h : s.w a = 0) (v : w295602 s.N ℂ) : (v674267 s E y *ᵥ v) a = v a := by
  obtain ⟨z, rfl⟩ := w020667 F v
  have : D.pm y * ad D.L ℂ (I • v337716 y) = D.pm y := by
    rw [w758509, pm, w046811, smul_mul_assoc, sub_mul, smul_mul_smul_comm, I_mul_I, mul_smul_comm, ← pow_succ, w178239 (v286093.w409743 hy),
      ← pow_two, smul_neg, sub_neg_eq_add, neg_one_smul, neg_add_eq_sub]
  rw [v997628 F, ← row F h, mulVec_mulVec z, this, row F h]
theorem w436357 {Z : w295602 s.N ℂ} (f : w560912 s.w (ad s.L ℂ Z)) {a : Fin s.N} (h : s.w a = 0) : Z a = 0 := by
  rw [← low F hy h Z, v674267, w605519, Pi.neg_apply, neg_eq_zero]
  refine sum_eq_zero (s := univ) fun c _ => mul_eq_zero.2 ((eq_or_ne (s.w c) 0).symm.imp (fun x => f a c (h ▸ x.bot_lt)) fun x => ?_)
  rw [← row F x, pm, w046811, pow_two]
  simp [mulVec_smul, smul_mulVec, sub_mulVec, ← mulVec_mulVec, w567354]
theorem w454723 (k : (w825663 s.L ℚ).det ≠ 0) : w420888 s.w (v674267 s E y) := fun i j l => by
  have nd : ∀ u : w295602 s.N ℂ, (∀ v, u ⬝ᵥ w825663 s.L ℂ *ᵥ v = 0) → u = 0 := fun u h => eq_zero_of_vecMul_eq_zero (M := w825663 s.L ℂ)
    (fun z => k (Rat.cast_injective (α := ℂ) (((Rat.castHom ℂ).map_det _).trans ((congrArg det (Matrix.ext fun _ _ =>
      Rat.cast_intCast _)).trans (z.trans Rat.cast_zero.symm)))))
    (funext fun a => (dotProduct_single_one _ a).symm.trans ((dotProduct_mulVec _ _ _).symm.trans (h (Pi.single a 1))))
  have sk := w519622 (L := s.L) (E *ᵥ (I • v337716 y))
  change ∀ u v, (v674267 s E y *ᵥ u) ⬝ᵥ _ = -(u ⬝ᵥ w825663 s.L ℂ *ᵥ v674267 s E y *ᵥ v) at sk
  have mid : ∀ v a, s.w a ≠ 2 → (v674267 s E y *ᵥ v674267 s E y *ᵥ v - v674267 s E y *ᵥ v) a = 0 := fun v a h => by
    obtain ⟨z, rfl⟩ := w020667 F v
    have : ad D.L ℂ (I • v337716 y) * ad D.L ℂ (I • v337716 y) - ad D.L ℂ (I • v337716 y) = (2 : ℂ) • D.v132842 y := by
      rw [w758509, v132842, w046811, smul_mul_smul_comm, I_mul_I, smul_neg, smul_inv_smul₀ two_ne_zero, pow_two, neg_one_smul, neg_add_rev,
        sub_eq_add_neg]
    rw [v997628 F, v997628 F, ← mulVec_sub, mulVec_mulVec z, ← sub_mulVec, this, smul_mulVec, mulVec_smul, Pi.smul_apply]
    exact smul_eq_zero_of_right _ ((dotProduct_mulVec (E a) _ z).trans (by rw [(F.2.2.2.2 a).1 h, zero_dotProduct]))
  have e : ∀ a, (s.w a : ℕ) ≠ s.w j → (Pi.single j 1 : w295602 s.N ℂ) a = 0 := fun a x => Pi.single_eq_of_ne (fun z => x (by rw [z])) 1
  rw [show v674267 s E y i j = (v674267 s E y *ᵥ Pi.single j 1) i by simp]
  by_cases c : s.w i = 0
  · rw [low F hy c, c]; simp [Pi.single_apply]
  by_cases c' : s.w j = 2
  · rw [eq_neg_of_add_eq_zero_left (nd (v674267 s E y *ᵥ Pi.single j 1 + Pi.single j 1) fun v => by
      rw [add_dotProduct, sk, neg_add_eq_sub, ← dotProduct_sub, ← mulVec_sub]
      exact w065835 fun a b x => (eq_or_ne (s.w b) 0).symm.imp (fun z => e a (by omega)) fun z => sub_eq_zero.2 (low F hy z v).symm),
      Pi.neg_apply, Pi.single_apply]
    split_ifs with x
    · rw [x, c']; norm_num
    · exact neg_zero
  have u := mid (Pi.single j 1) i (by omega)
  rw [eq_neg_of_add_eq_zero_left (nd (v674267 s E y *ᵥ v674267 s E y *ᵥ Pi.single j 1 + v674267 s E y *ᵥ Pi.single j 1) fun v => by
    rw [add_dotProduct, sk, sk, sk, neg_neg, ← sub_eq_add_neg, ← dotProduct_sub, ← mulVec_sub]
    exact w065835 fun a b x => (eq_or_ne (s.w b) 2).imp (fun z => e a (by omega)) (mid v b)), Pi.sub_apply, Pi.neg_apply] at u
  rw [show (s.w i : ℕ) = 1 by omega, Nat.cast_one, sub_self, ite_self]
  linear_combination -u / 2
end

variable {C : D.v410370} {p : ℕ} [Fact p.Prime] (e : w579524 D C p) {R : Type} [CommRing R]
abbrev w518100 : Ideal e.W := Ideal.span {(p : e.W)}
structure w947202 : Prop where
  w895915 : w380013.w557007
  w644784 : w380013.w460388
  c2 : F.w171972
  ok : ∀ M, ∀ a ∈ e.𝒜 M, (∃ φ, w933418.Lift a φ) ∧ ∀ φ, w933418.Lift a φ → ∀ x G, w394300 e a e.w836620 x G → w664428 p e.H (e.v157470 a φ) e.w836620 x G
  fb : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, w933418.Lift a φ → ∀ x, ∃ G, w664428 p e.H (e.v157470 a φ) e.w836620 x G
  wn : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, w933418.Lift a φ → ∀ x G, w664428 p e.H (e.v157470 a φ) e.w836620 x G → w102026 p e.H e.μ ⊤ G
  ty : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, w933418.Lift a φ → ∀ x x' Y, w568236 e.H (e.v157470 a φ) (w518100 e) x x' Y →
    w476069.w095252 (w518100 e) Y 1 ∧ (w925180 e.H e.μ Y → x' = x)
  nat : ∀ M M', ∀ a ∈ e.𝒜 M, ∀ b ∈ e.𝒜 M', ∀ φ φ' η Γ, w933418.Lift a φ → w933418.Lift b φ' → w933418.Flat a b η Γ → ∀ x x' Y Y',
    w568236 e.H (e.v157470 a φ) (w518100 e) x x' Y → w568236 e.H (e.v157470 b φ') (w518100 e) (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
theorem v706521 (w895915 : w380013.w557007) (w644784 : w380013.w460388) (c2 : F.w171972) (ok : w380013.w183076) (ty : w380013.w090124) (nat : w380013.w670887) (fb : w380013.w920562) (w656176 : w380013.w366161) :
    w380013.w632955 fun e _ => w947202 e := fun D C g S => by
  obtain ⟨c₀, -, h0⟩ := ok D C g S
  obtain ⟨c₁, -, h1⟩ := ty _ _ _ g.hH.1
  obtain ⟨c₂, -, h2⟩ := nat _ _ _ g.hH.1
  obtain ⟨c₃, -, h3⟩ := fb _ _ _ g.hH.1
  obtain ⟨c₄, -, h4⟩ := w656176 _ _ _ g.hH.1
  refine ⟨c₀ + c₁ + c₂ + c₃ + c₄ + 4, by omega, fun p _ e x l => ?_⟩
  replace h0 := h0 p e x (by omega)
  subst x
  obtain ⟨-, pad, -, w384715, -⟩ := w644784.2 p e.toLoc
  have mu : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by have := e.hH.2.2 i; omega)
  have hp := e.v.hp.1
  have pd : w380013.w544874 p (w518100 e) p := ⟨pad.1, pad.1, pad.2, Ideal.mem_span_singleton_self _, Ideal.mem_span_singleton_self _,
    w612098 hp (by omega) pad.2⟩
  refine ⟨w895915, w644784, c2, fun M a m => ⟨(h0 M a m).1, fun φ f x G ⟨ψ, k, u⟩ => ((h0 M a m).2 ψ k).2 φ f _ _ x G pad w384715 u⟩,
    fun M a m φ f x => (h3 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ x pad w384715).1.exists,
    fun M a m φ f x G u => ((h3 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ x pad w384715).2 G u).1,
    fun M a m φ f x x' Y t => ?_, fun M M' a m b m' φ φ' η Γ f f' fl x x' Y Y' t t' =>
      h2 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ _ ⊤ η Γ ((h0 M' b m').2 φ' f').1 (fun i => ?_) _ _ x x' Y Y' pd t.1 t t'⟩
  · have T := fun x x' => h1 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ x x' pd
    have w457948 : v974137 (w518100 e) x x := fun r => sub_self (x r) ▸ zero_mem _
    obtain ⟨⟨Y₁, u, w⟩, z⟩ := T x x w457948
    obtain rfl : Y₁ = 1 := (z _ u).1.1.1.mul_left_cancel ((w _ ((z _ u).2.2.2 x _ w457948 u)).trans (mul_one _).symm)
    have ex : w380013.ex e.H ((p : e.W) • (0 : w295602 e.s.N e.W)) = 1 := by simp [w380013.ex, w611040]
    exact ⟨((T x x' t.1).2 Y t).2.1, fun fl => ((h4 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ x pd).1 0
      fun i z => (z rfl).elim).unique ⟨t.1, Y, t, ((congrArg (Y * ·) ex).trans (mul_one Y)).symm ▸ fl⟩
        ⟨w457948, 1, u, ((one_mul _).trans ex).symm ▸ fun i j l => one_apply_ne fun z => l.ne (by rw [z])⟩⟩
  · have := fl i
    rw [← e.hH.2.1] at this
    simpa only [w373940, w579524.v157470, RingHom.id_apply, a.dt, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true] using this

theorem w146442 {G : w427199 e.s.N R} : w925180 e.H e.μ G ↔ w560912 e.s.w G := forall₂_congr fun i j => imp_congr_left (by
  have := e.hH.2.2 i; have := e.hH.2.2 j; omega)
theorem w925577 {z : e.w.V} : IsUnit z ↔ 1 ≤ e.v.ν z := ⟨fun h => by
  obtain ⟨b, x⟩ := h.exists_right_inv
  have := congrArg (fun t : e.w.V => e.v.ν t) x
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one] at this
  exact this.ge.trans (mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.w285451 _).1 b.2)), fun h => .of_mul_eq_one
    ⟨z.1⁻¹, (e.w285451 _).2 (map_inv₀ e.v.ν z.1 ▸ inv_le_one_of_one_le₀ h)⟩ (Subtype.ext (mul_inv_cancel₀ (e.v.ν.pos_iff.1 (one_pos.trans_le h))))⟩
theorem v356439 {z : ℂ} : e.w.V.valuation z < 1 ↔ e.v.ν z < 1 := by
  rcases eq_or_ne z 0 with rfl | x
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ (e.v.ν.pos x), ← inv_le_one₀ ((Valuation.pos_iff _).2 x), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e.w285451]
theorem w227771 (w895915 : w380013.w557007) (w644784 : w380013.w460388) {M : ℕ} (a : w289150 e.w C e.s M) (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R)
    (w513829 : IsUnit (x (of fun i j => a.d i (f j)).det)) (hf : ∀ j, x (f j) ∈ e.ι.range) : ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x := by
  obtain ⟨⟨-, h, w382937⟩, pad, -, -, -, -, w398963, -⟩ := w644784.2 p e.toLoc
  have inj : Function.Injective e.ι := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1) h))
  have mm : ∀ z : e.w.V, z ∈ IsLocalRing.maximalIdeal _ ↔ e.v.ν z < 1 := fun z => (w925577 e).not.trans not_le
  have un : ∀ a, IsUnit (e.ι a) → IsUnit a := fun a h => by
    replace h : 1 ≤ e.v.ν a.1 := (w925577 e).1 h
    exact .of_mul_eq_one ⟨a.1⁻¹, (e.w285451 _).2 ((map_inv₀ e.v.ν a.1.1).trans_le (inv_le_one_of_one_le₀ h))⟩
      (Subtype.ext (mul_inv_cancel₀ fun z => by rw [z] at h; norm_num at h))
  obtain ⟨f₀, w368920, -⟩ := a.w368920
  obtain ⟨s, w785716⟩ := w632988 w368920
  obtain ⟨_, ⟨S, rfl⟩, l, H⟩ := w512300 (w895915 p _ _ a.t ⟨a.w589363, a.w619158⟩ a.w368920) a.dt e.ι pad.2 (fun z => by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact (w398963 z).imp fun b k => (Ideal.Quotient.eq.2 ((mm _).2 k)).symm)
    ((Ideal.ext fun b => Ideal.Quotient.eq_zero_iff_mem.trans (not_congr ⟨un b, fun u => u.map e.ι⟩)).trans
      (w382937.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ)))) un w785716 w513829 hf
  obtain ⟨ρ, w288486, w873201, hρ⟩ : ∃ ρ : ℝ, ρ < 1 ∧ 0 ≤ ρ ∧ ∀ z ∈ S, e.v.ν z.1 ≤ ρ := by
    obtain ⟨z, m, k⟩ := (S.image (fun z => e.v.ν z.1) ∪ {0}).exists_max_image id (by simp)
    refine ⟨z, ?_, k 0 (by simp), fun y h => k _ (mem_union_left _ (mem_image_of_mem _ h))⟩
    rcases mem_union.1 m with m | m
    · obtain ⟨y, h, rfl⟩ := mem_image.1 m
      exact (mm y).1 (l (Ideal.subset_span h))
    · exact mem_singleton.1 m ▸ one_pos
  have ad : ∀ (r : ℝ) (y z : e.w.V), e.v.ν y.1 ≤ r → e.v.ν z.1 ≤ r → e.v.ν (y + z).1 ≤ r := fun r y z a b =>
    (e.v.w173738 _ _).trans (max_le a b)
  have P : ∀ n, ∀ z ∈ Ideal.span (S : Set e.w.V) ^ n, e.v.ν z.1 ≤ ρ ^ n := fun n => by
    induction n with
    | zero => exact fun z _ => (e.w285451 _).1 z.2
    | succ n ih =>
      refine fun z m => Submodule.mul_induction_on (C := fun z => e.v.ν z.1 ≤ ρ ^ (n + 1)) (pow_succ (Ideal.span (S : Set e.w.V)) n ▸ m)
        (fun y a z b => ?_) (ad _)
      refine (map_mul e.v.ν y.1 z.1).trans_le (pow_succ ρ n ▸ mul_le_mul (ih y a) ?_ (e.v.ν.nonneg _) (pow_nonneg w873201 n))
      exact Submodule.span_induction (p := fun z _ => e.v.ν z.1 ≤ ρ) hρ (e.v.ν.map_zero.trans_le w873201) (fun y z _ _ => ad _ y z)
        (fun c z _ k => ((map_mul e.v.ν c.1 z.1).trans_le (mul_le_of_le_one_left (e.v.ν.nonneg _) ((e.w285451 _).1 c.2))).trans k) b
  have K : ∀ r, (x r).1 ∈ e.K := fun r => (e.hK.2 _).2 fun ε k => by
    obtain ⟨n, u⟩ := exists_pow_lt_of_lt_one k w288486
    obtain ⟨b, w⟩ := H n r
    obtain ⟨c, m, z⟩ := (e.hK.2 _).1 b.1.2 ε k
    exact ⟨c, m, sub_add_sub_cancel (x r).1 b.1.1 c ▸ Top.w959494.w042047 e.v.w173738 ((P n _ w).trans_lt u) z⟩
  exact ⟨((e.w.V.subtype.comp x).codRestrict e.K K).codRestrict e.W fun r => (x r).2, rfl⟩
theorem w589173 (w895915 : w380013.w557007) (w644784 : w380013.w460388) : w850733 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ e _ _ _ a _ => w227771 e w895915 w644784 a⟩

end w581521.w851932
