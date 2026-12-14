import P.M16444
import P.M78877
import P.M97843
import P.M87200
import P.M02019
import P.M52827

set_option autoImplicit false
noncomputable section
namespace w399838.w814828
open Matrix w581521 w581521.w380013 IntermediateField w060607

def w454527 (F : ℕ → ℕ) : Prop := ∀ (D : w063846) 𝔱 R, Top.w976102 D → w424436.w545581 R D D.y₀ 𝔱 → ∃ (l : ℕ) (H : w692049.w555103 D.n l) (P : w427199 D.n ℂ),
  v721114 H.L (F R) ∧ w424436.w943200 (F R) P ∧ w476069.Std H ∧ IsUnit P ∧ (∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P) ∧
    ∀ x, w476069.w111766 H x → P *ᵥ x ∈ Submodule.span ℂ (v337716 '' (w398963 𝔱 : Set (w295602 D.n ℝ)))
namespace w882135
variable {R R' n : ℕ} {F : ℕ → ℕ} {D : w063846}
theorem w920146 {L : w148367 n} (h : v721114 L R) (l : R ≤ R') : v721114 L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem w959608 (h : w224615 D R) (l : R ≤ R') : w224615 D R' := ⟨h.1.trans l, w920146 h.2.1 l, fun j => w758391 (h.2.2 j) l⟩
theorem w319274 {σ B : Type} [CommRing B] {ρ : σ → B} {a : B} (h : w399838.C.w901829 R ρ a) (l : R ≤ R') : w399838.C.w901829 R' ρ a :=
  h.imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).trans (Int.ofNat_le.2 l)⟩, p.2⟩
theorem w919117 {C : D.v410370} {s K N} {a : w933418.w132440 C s K N} (h : w399838.C.w294455 R a) (l : R ≤ R') : w399838.C.w294455 R' a :=
  let ⟨n, υ, ζ, p, q, u, v, w⟩ := h
  ⟨n, υ, ζ, ⟨p.1.trans l, p.2.1, w399838.K.P.w377051 p.2.2 l⟩, ⟨w758391 q.1 l, q.2⟩, w319274 u l, fun i => w319274 (v i) l,
    fun b => ⟨(w b).1, fun i => w319274 ((w b).2.1 i) l, fun i => w319274 ((w b).2.2 i) l⟩⟩
theorem w673024 {C : D.v410370} {g : w837581 D C} (h : w413139 R g) (l : R ≤ R') : w413139 R' g :=
  let ⟨a, b, c, d, e, f, k⟩ := h
  ⟨w959608 a l, b.trans l, w920146 c l, w920146 d l, fun i j => w758391 (e i j) l, f.trans l, fun x y => w919117 (k x y) l⟩
theorem w584625 {q : ℚ} (h : w123946 R q) : w123946 R (q : ℂ) := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans (by rw [p.2.2.2, map_zero])⟩
theorem w039467 {z : ℂ} (h : w123946 R z) : IsAlgebraic ℚ z :=
  let ⟨P, p⟩ := h; IsAlgebraic.extendScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩
theorem w395834 (w085240 : K.w061500) {U : w508236 n} (h : w424436.w496833 R U) (l : R.factorial * R ≤ R') : w234091.w591806 U R' :=
  h.trans (Submodule.span_le.2 fun x ⟨u, s⟩ => by
    have q := fun i => (w085240 R _ (w584625 (s i))).2.2.2.2.2.2 _ rfl
    choose c hc using fun i => Nat.dvd_factorial (x i).den_pos (q i).1
    have f : (R.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
    rw [← inv_smul_smul₀ f x]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨U.smul_mem _ u, fun i => c i * (x i).num, funext fun i => ?_, fun i => ?_⟩)
    · rw [Pi.smul_apply, smul_eq_mul, hc i, w684624, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
      push_cast; rfl
    · rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul (Int.ofNat_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ (hc i).symm))) (q i).2 (abs_nonneg _)
        (Int.natCast_nonneg _)).trans (by exact_mod_cast l))
theorem w963061 (g : w265480 F) (R : ℕ) : R ≤ F R := (w693945.v381367 le_rfl).trans (g.le R)
theorem w298627 (g : w265480 F) {k : ℕ} (h : k ≤ 99) : F^[k] R ≤ w733626 F R := Function.monotone_iterate_of_id_le (w963061 g) h R
theorem w774495 (g : w265480 F) (w085240 : K.w061500) {c 𝔱} (h : w424436.w545581 R D c 𝔱) : M.w269095 D c 𝔱 (F R) :=
  ⟨w959608 h.1 (w963061 g R), h.2.1, fun j => w758391 (h.2.2.2 j.1) (w963061 g R), w395834 w085240 h.2.2.1
    ((w693945.up (w693945.v665522 h.1.1 (w693945.w249014 (j := 0) h.1.1 le_rfl) (w693945.v381367 le_rfl))).trans (g.le R))⟩
theorem v062926 {ζ : ℂ} {σ : ℂ ≃+* ℂ} (h : σ ζ = ζ) : ∀ a ∈ adjoin ℚ {ζ}, σ a = a := fun _ ha =>
  (adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField σ.toRingHom.toRatAlgHom.commutes)).2
    (Set.singleton_subset_iff.2 h) ha

theorem w233055 {S : w911996} (g : w265480 F) (w085240 : K.w061500) (w397363 : K.w663842) (w644784 : w460388) (nm : ∀ D R, w224615 D R → (S.C D).r 3 ≤ F R)
    (sl : w424436.w243879 F) {G : ℕ → ℕ} (w763651 : w454527 G) (w733344 : ∀ R, G R ≤ F^[4] R)
    (mod : M.v824674 F S fun R 𝒢 => ∀ a ∈ 𝒢, w399838.C.w294455 R a) (all : M.w588762 F S) :
    w007045 (w733626 F) S := fun D R sd w996693 => by
  obtain ⟨𝔱, b⟩ := (sl D R sd w996693).1
  have w583709 := w774495 g w085240 b
  obtain ⟨s, l, H, μ, r, N₀, K, 𝒢, ⟨h1, h2, h3⟩, s1, h4, w080042, h5, w911673, s2, w624511, w886459, h7, w376869⟩ :=
    mod D _ 𝔱 1 _ w583709 one_pos (le_trans (by norm_num) w583709.1.1)
  obtain ⟨l₀, H₀, P₀, m1, w066881, w894543, w258653, w743280⟩ := w763651 D 𝔱 _ w996693 b
  have w457948 := And.intro w894543 (And.intro w258653 (And.intro (fun i j => w039467 (w066881 i j)) w743280))
  have u := w733344 (F R)
  have u0 : F R ≤ F^[4] (F R) := Function.monotone_iterate_of_id_le (w963061 g) (by omega : 0 ≤ 4) _
  have w780697 : F (F (F R)) ≤ F^[4] (F R) := Function.monotone_iterate_of_id_le (w963061 g) (by omega : 2 ≤ 4) _
  obtain ⟨-, -, ζ, w617143, -, w574720, -⟩ := w397363 _ {z | w123946 (F^[4] (F R)) z} (b.1.1.trans u0) fun _ => id
  have w209388 := fun (σ : ℂ ≃+* ℂ) (h : σ ζ = ζ) a (ha : a ∈ M.w976467 (F^[4] (F R))) => v062926 h a (w574720.ge ha)
  have w020316 := fun σ h a (ha : a ∈ K) => w209388 σ h a (adjoin.mono ℚ _ _ (fun _ y => w758391 y w780697) (w624511 ha))
  have t1 : F R ≤ w733626 F R := w298627 (k := 1) g (by omega)
  have w823203 : F (F (F R)) ≤ w733626 F R := w298627 (k := 3) g (by omega)
  refine ⟨⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, r, N₀, K, 𝒢, 𝔱, b.2.1, ⟨h4, h5, w911673, h7⟩, l₀, H₀, P₀, w457948⟩, ζ, w673024 ⟨w959608 b.1 u0,
    (nm D R sd).trans u0, w920146 s1 w780697, w920146 m1 u, fun i j => w758391 (w066881 i j) u, s2.trans w780697,
    fun a y => w919117 (w886459 a y) w780697⟩ (w298627 (k := 5) g (by omega)),
    w758391 w617143 ((w693945.w743159 (by omega)).trans ((g.le _).trans (w298627 (k := 6) g (by omega)))), fun p hp v hc cp hz => ?_⟩
  obtain ⟨⟨sh, v', w423014, w, w285451, K₀, σ, hK, ϖ, hϖ⟩, rfl, rfl⟩ := w644784.1 p v ⟨s, l, H, μ, h2, h1.symm, h3⟩ cp
  have n0 : ¬ p ∣ N₀ := fun e => (Nat.le_of_dvd h5 e).not_gt (by omega)
  let e : Loc p := ⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, v', w423014, w, w285451, K₀, σ, hK, ϖ, hϖ⟩
  obtain ⟨δ, sp, cr⟩ := (w376869 p (by omega) w).2 fun a ha w573381 => e.v269580.2 (by
    have := (v'.fr a).2 ((w285451 a).1 w573381)
    rwa [w020316 _ hz a ha, AbsoluteValue.map_sub] at this)
  obtain ⟨𝒜, Φ, cr⟩ := cr ⟨(w644784.2 p e).2.2.1.2, v', w423014, w285451⟩
  have a := (all D D R sd sd p hp.out (by omega) w.V w.lt w.lt).2
  exact ⟨⟨e, r, N₀, K, 𝒢, 𝔱, b.2.1, ⟨h4, h5, w911673, h7⟩, l₀, H₀, P₀, w457948, δ, 𝒜, Φ, ⟨n0, w020316 _ hz, fun i j =>
    w209388 _ hz _ (subset_adjoin _ _ (w758391 (w066881 i j) u))⟩, sp, cr, a.1, a.2, w080042⟩, rfl, rfl⟩

end w882135
end w399838.w814828
