import P.M73633
import P.M18775
import P.M29533
import P.M21989
import P.M79938

set_option autoImplicit false
noncomputable section
namespace w399838.G
open w581521 w581521.v568754 w581521.w234091 w581521.w234091.w544874 Matrix MvPolynomial Set w399838.U.w313887
open w299695 (w981314 w042895)
open w810138 (w478944)
open w810138.F (w357546 v089376)
variable {D D' E : w063846} {M R d δ : ℕ} {K : IntermediateField ℚ ℂ} {κ : Type} [Fintype κ]

section
omit [Fintype κ]
variable {x y z : κ → ℂ}
theorem w203803 (h : w478944 x y) : w478944 y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem w864450 (h : w478944 x y) (h' : w478944 y z) : w478944 x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem w294847 {c} (a : x c ≠ 0) (w253539 : y ≠ 0) : w478944 x y ↔ ∀ i, eval y (X i - C (x i / x c) * X c) = 0 := by
  simp only [map_sub, map_mul, eval_X, eval_C, sub_eq_zero]
  refine ⟨fun ⟨s, _, e⟩ i => by simp only [e, Pi.smul_apply, smul_eq_mul]; field_simp, fun h => ?_⟩
  have e : y = (y c / x c) • x := funext fun i => by rw [h i, Pi.smul_apply, smul_eq_mul]; ring
  exact ⟨_, fun b => w253539 (by rw [e, b, zero_smul]), e⟩
theorem w184296 {S : Subfield ℂ} {a : ℂ} (h : a ∈ S) (i c : κ) : w042895 S 1 (X i - C a * X c) := by
  classical
  have k : ∀ (i : κ) m, (X i : MvPolynomial κ ℂ).coeff m ∈ S := fun i m => by
    rw [X, coeff_monomial]
    split_ifs
    exacts [one_mem _, zero_mem _]
  exact ⟨⟨1, le_rfl, (isHomogeneous_X ℂ i).sub (isHomogeneous_C_mul_X a c)⟩, fun m => by
    rw [coeff_sub, coeff_C_mul]; exact sub_mem (k i m) (mul_mem h (k c m))⟩
end
theorem w125472 {B : Type} {Y V : Set B} {θ : B → κ → ℂ} {S : Set ℂ} (h : w981314 Y θ S δ V) {σ : ℂ ≃+* ℂ} (f : ∀ z ∈ S, σ z = z)
    {a b} (u : a ∈ V) (w : b ∈ Y) (p : w478944 (fun i => σ (θ a i)) (θ b)) : b ∈ V := by
  obtain ⟨T, t, rfl⟩ := h
  obtain ⟨s, -, e⟩ := p
  refine ⟨w, fun P m => ?_⟩
  obtain ⟨⟨k, -, q⟩, c⟩ := t P m
  have := (map_eval σ.toRingHom _ P).symm.trans ((congrArg _ (u.2 P m)).trans (map_zero _))
  rw [show map σ.toRingHom P = P from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans (f _ (c n))] at this
  rw [e]
  exact (w615984 q s _).trans (mul_eq_zero_of_right _ this)
theorem w134266 (h : v715206 d K) : Countable K.toSubfield ∧ 0 < d := by
  obtain ⟨m, t, L, -, h1, h2, rfl⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max
    (IntermediateField.adjoin ℚ (range t)) L).trans (max_le ((IntermediateField.cardinalMk_adjoin_le _ _).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact ⟨this, Module.finrank_pos.trans_le h2⟩
theorem w570714 (fl : w399838.K.w663842) (b : w524132 R) (h : v715206 d K) : ∃ K', v715206 (d * A 1 R) K' ∧ K ≤ K' ∧ ∀ z, w123946 R z → z ∈ K' := by
  obtain ⟨-, -, ζ, ⟨P, p0, p1, -, p2⟩, i, e, -⟩ := fl R {z | w123946 R z} b fun _ => id
  obtain ⟨m, t, L, a1, a2, a3, rfl⟩ := h
  have j : IsIntegral (IntermediateField.adjoin ℚ (range t)) ζ := i.tower_top
  have := IntermediateField.adjoin.finiteDimensional j
  exact ⟨_, ⟨m, t, L ⊔ IntermediateField.adjoin _ {ζ}, a1, IntermediateField.finiteDimensional_sup _ _,
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul a3 ((IntermediateField.adjoin.finrank j).trans_le
      ((Polynomial.natDegree_le_of_dvd (minpoly.dvd _ ζ ((Polynomial.aeval_map_algebraMap _ ζ P).trans p2))
        (Polynomial.map_ne_zero_iff (RingHom.injective_int _) |>.2 p0)).trans (Polynomial.natDegree_map_le.trans p1)))), rfl⟩,
    fun _ u => le_sup_left (a := L) u, fun z u => (IntermediateField.adjoin_simple_le_iff
      (K := (L ⊔ IntermediateField.adjoin _ {ζ}).restrictScalars ℚ)).2 (le_sup_right (a := L) (IntermediateField.mem_adjoin_simple_self _ ζ)) (e.ge (IntermediateField.subset_adjoin ℚ _ u))⟩
theorem w596892 {x y n m a : ℕ} (w501625 : 3 ≤ y) (h : x ≤ y ^ n) (l : m ≤ a) : (x + 2) ^ m ≤ y ^ ((n + 1) * a) := by
  have := Nat.one_le_pow n y (by omega)
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (by rw [pow_succ]; nlinarith) m).trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) l)
theorem w641225 {θ : w295602 D.n ℝ → κ → ℂ} {𝒯} (lv : F.w249175) (B : D.Base M θ 𝒯) {p} (u : p ∈ D.X) : w981314 D.X θ univ 1 (w059429 (D.w499190 M) {p}) := by
  obtain ⟨c, a⟩ := Function.ne_iff.1 (B.model.ne p u)
  refine ⟨_, forall_mem_range.2 fun i => w184296 (S := ⊤) (a := θ p i / θ p c) trivial i c, Set.ext fun y => ⟨?_, fun w =>
    ((B.sep p u y w.1).1 ((w294847 a (B.model.ne y w.1)).2 (forall_mem_range.1 w.2))).imp fun _ k => ⟨k.1, p, rfl, k.2⟩⟩⟩
  rintro ⟨γ, g, _, rfl, rfl⟩
  have w := w893910 lv g u
  exact ⟨w, forall_mem_range.2 ((w294847 a (B.model.ne _ w)).1 ((B.sep _ u _ w).2 ⟨γ, g, rfl⟩))⟩
theorem w739797 (lv : F.w249175) (fr : w640954) (ho : w444342) {r : ℕ} {θ : Fin r → w196953 D.L D.y₀ → ℂ} {ζ} (m : v827334 D.L D.y₀ θ M R ζ) {p}
    (h : Over D.L D.y₀ θ K p) : w651722 D.L D.y₀ θ K (1 : ℕ) (w059429 (D.w499190 M) {p}) := by
  obtain ⟨e, e0, e1, e2, -⟩ := w558391.w622782 (Γ := D.w499190 M) lv fr ho fun _ u => w648609 lv (v905798 lv u)
  obtain ⟨k, -, -, f, -⟩ := m.form
  choose φ f1 f2 using fun i => e2 _ k (f i)
  have q : ∀ y ∈ D.X, ∀ x, x ∈ v439092 D.L D.y₀ θ {y} ↔ w478944 (fun i => φ i y) x := fun y u x =>
    have o : ∀ G, w012146 D.L D.y₀ y G → w478944 (fun i => θ i G) fun i => φ i y := fun G g =>
      ⟨_, pow_ne_zero k (e0 y G g), funext fun i => (f2 i y G g).symm.trans (mul_comm _ _)⟩
    ⟨fun ⟨_, a, G, g, s⟩ => w864450 (w203803 (o G (a ▸ g))) s, fun s => (e1 y u).elim fun G g => ⟨y, rfl, G, g, w864450 (o G g) s⟩⟩
  have r : ∀ x : Fin r → ℂ, w478944 x x := fun x => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have n : ∀ y ∈ D.X, ∀ x ∈ v439092 D.L D.y₀ θ {y}, x ≠ 0 := fun y u x ⟨_, a, b⟩ z => m.ne ⟨_, a ▸ u, z ▸ b⟩
  have n' := fun y u => n y u _ ((q y u _).2 (r _))
  obtain ⟨c, a⟩ := Function.ne_iff.1 (n' p h.1)
  replace a := fun {y} => w294847 (x := fun i => φ i p) (y := y) a
  refine ⟨_, forall_mem_range.2 fun i => let t := w184296 (S := K.toSubfield) (h.2 _ ((q p h.1 _).2 (r _)) i c) i c
    ⟨Nat.cast_le.2 (t.1.elim fun _ w => w.2.totalDegree_le.trans w.1), t.2⟩, Set.ext fun y => ⟨?_, fun w => ?_⟩⟩
  · rintro ⟨γ, g, _, rfl, rfl⟩
    have w := w893910 lv g h.1
    have o := funext fun i => (f1 i).2.1 γ g _ h.1
    exact ⟨w, forall_mem_range.2 fun i x t => (a (n _ w x t)).1 (w864450 ⟨_, fun z => n' _ w (o.trans
      (funext fun i => mul_eq_zero_of_left z _)), o⟩ ((q _ w x).1 t)) i⟩
  · have o := (a (n' y w.1)).2 fun i => w.2 _ ⟨i, rfl⟩ _ ((q y w.1 _).2 (r _))
    exact (m.sep p h.1 y w.1 (Set.ext fun x => (q p h.1 x).trans (Iff.trans ⟨w864450 (w203803 o), w864450 o⟩
      (q y w.1 x).symm))).imp fun _ t => ⟨t.1, p, rfl, t.2⟩
theorem w767269 (n1 : w810138.F.w966260) (w595371 : w810138.F.w738794) (lv : F.w249175) (w959335 : w288750) (w603763 : w812411) (fr : w846000) (al : w655437) (ms : w167898) {θ : w295602 D.n ℝ → κ → ℂ} {𝒯}
    (l : v080436 M R) (sd : w224615 D R) (B : D.Base M θ 𝒯) {ζ c k} (h : w399838.F.w617510 D M θ ζ c k) (f : v715206 d K) (z : ζ ∈ K) {p}
    (v : w981314 D.X θ K δ (w059429 (D.w499190 M) {p})) : ∃ γ ∈ D.w499190 M, w591806 (D.v804134 (v089970 γ p)) (((c δ 1 * d) ^ k + 2) ^ A 9 R) := by
  have g : D.w499190 M ≤ D.w499190 1 := fun _ u => w648609 lv (v905798 lv u)
  have cl := fun W => (fr D _ g W).trans ((w603763 D _ g).2.1 W)
  have w := (cl _).2 ((w959335 D M _ θ 𝒯 l.1 l.2.1 B _).1 (w666083 v).1)
  have o : p ∈ w059429 (D.w499190 M) {p} := w828154 _ _ rfl
  have i : ∀ Y, w059429 (D.w499190 M) Y = Y → p ∈ Y → w059429 (D.w499190 M) {p} ⊆ Y := fun Y a b _ ⟨γ, u, _, s, t⟩ => t ▸ w341202.1 a γ u _ (s ▸ b)
  obtain ⟨-, _, -, -, h⟩ := (h _ le_rfl g _ w).2 δ d 1 K one_pos f z v
  obtain ⟨-, _, s, T, t1, t2, rfl⟩ := h _ ⟨⟨w, ⟨p, o⟩, fun Y Z a b u => (u o).imp (i Y ((cl Y).1 a).2) (i Z ((cl Z).1 b).2)⟩,
    subset_rfl, fun _ _ a b => (a.2 b).elim⟩
  obtain ⟨γ, u, x, m, rfl⟩ := s.1.2 o
  have a : D.w668408 _ x := ⟨m.1, t2, m.2⟩
  have b := L.w958473 m.1
  refine ⟨_, inv_mem u, (w303234 γ x).symm ▸ ms D R sd.1 sd.2.1 _ x _ a ?_ (Submodule.span_mono (forall_mem_image.2 fun y j =>
    ⟨Submodule.subset_span ⟨y, j, rfl⟩, y, rfl, fun i => by exact_mod_cast t1 y j i⟩))⟩
  rw [← (al D M _ θ 𝒯 l.1 l.2.1 B _ x (L.w115923 a)).2, w063846.sd, ← (al D M _ θ 𝒯 l.1 l.2.1 B _ x (L.w115923 b)).2, ← (w405687 a).2,
    ← (w405687 b).2]
  exact (n1 _ _ _ (w595371 _ _ _ θ 𝒯 B.model).1).2.2.2.1 _ _ (s.2 ⟨⟨_, b.2.1, ⟨x, b.1, b.2.2⟩, rfl⟩,
    i _ (w573963 le_rfl _) ⟨γ, u, x, ⟨b.1, b.2.2⟩, rfl⟩⟩)
theorem w710101 (f : Fin D.n → Fin E.n) (w059037 : ∀ x y, (fun a => (ad E.L ℚ x *ᵥ y) (f a)) = ad D.L ℚ (fun a => x (f a)) *ᵥ fun a => y (f a))
    (m : ∀ z ∈ E.X, (fun a => z (f a)) ∈ D.X) (b : w524132 R) : ∃ α, w599178 R α ∧ w271790 E D α 0 ∧ ∀ z, w343542 α *ᵥ z + 0 = fun a => z (f a) := by
  have k : ∀ z : w295602 E.n ℚ, (of fun a k => if f a = k then 1 else 0) *ᵥ z = fun a => z (f a) := fun z => funext fun a => by
    simp [mulVec, dotProduct]
  have k' : ∀ z, w343542 (of fun a k => if f a = k then 1 else 0) *ᵥ z + 0 = fun a => z (f a) := fun z => funext fun a => by
    simp [w343542, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  refine ⟨_, fun a k => w037932 b (by simp only [of_apply]; split_ifs <;> simp), ⟨fun x => ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, w059037], ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩,
    fun z u => k' z ▸ m z u⟩, k'⟩
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(v286093.w536226 (v929462 D)).2.1, zero_mem _⟩ : D.v804134 0 ≤ ⊥) u), mulVec_zero]
theorem w108355 (h : w224615 D R) : ∃ (E : w063846) (e : Fin D.n ⊕ Fin D.n ≃ Fin E.n), w028215 e ∧ w224615 E (R + R) := by
  have a := w899648 h (le_self_add (b := R))
  refine ⟨w406886.w184345 D D, w406886.w221971 _ _, ⟨fun _ _ x x' => w406886.w091808 x x', w406886.w719340, rfl⟩, a.1, ⟨add_le_add h.2.1.1 h.2.1.1, fun i j k => ?_⟩,
    fun ⟨i, _⟩ => ?_⟩ <;> obtain ⟨i, rfl⟩ := (w406886.w221971 D.n D.n).surjective i
  · obtain ⟨j, rfl⟩ := (w406886.w221971 D.n D.n).surjective j
    obtain ⟨k, rfl⟩ := (w406886.w221971 D.n D.n).surjective k
    have z : |(0 : ℤ)| ≤ (R + R : ℕ) := Int.natCast_nonneg _
    change |w406886.w426023 (α := w427199 (D.n + D.n) ℤ) _ _ _ _ _| ≤ _
    rw [w406886.w932835]
    rcases i with i | i <;> refine (congrArg abs (w406886.w970106 _ j k)).trans_le ?_ <;> rcases j with j | j <;> rcases k with k | k <;>
      first | exact z | exact a.2.1.2 i j k
  · change w123946 _ (w406886.w426023 _ _ (w406886.w221971 D.n D.n i))
    rw [w406886.w932835]
    rcases i with i | i <;> exact a.2.2 (i, ())
theorem den (lv : F.w249175) (w599009 : F.w997614) (w341874 : w447751) {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : w028215 e) (sd : w224615 E R) {x} {φ : w427199 D.n ℚ}
    (p : ∀ a ∈ D.v804134 x, ∀ b ∈ D.v804134 x, φ *ᵥ (ad D.L ℚ a *ᵥ b) = ad D.L ℚ (φ *ᵥ a) *ᵥ (φ *ᵥ b)) (z : w426023 e x (w343542 φ *ᵥ x) ∈ E.X) {α β Y}
    (g : v908891 e α β ∈ E.w499190 M) (t : w591806 (E.v804134 (v089970 (v908891 e α β) (w426023 e x (w343542 φ *ᵥ x)))) Y) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (Y + 2) ^ A 9 R ∧ ∀ a, w684624 a ∈ D.v804134 x → ∃ b, (N : ℚ) • φ *ᵥ w684624 a = w684624 b := by
  have i := L.w958473 ((w719340 h _ _).1 z).1
  have q : ∀ ψ : ℝ →ₗ[ℚ] ℚ, w426023 e (ψ ∘ x) (φ *ᵥ (ψ ∘ x)) = ψ ∘ w426023 e x (w343542 φ *ᵥ x) := fun ψ =>
    (congrArg (w426023 e _) (L.w717446 ψ φ x).symm).trans (w626122 x _ ψ).symm
  have r := fun a w a' w' => (congrArg (w426023 e (ad D.L ℚ a *ᵥ a')) (p a w a' w')).trans (w936440 h _ _ _ _).symm
  rw [← v286093.w555126, (w599009 E E _ _ _ ((lv E 1).2 _ (v905798 lv g)) (v286093.w536226 z)).2.2.2.1] at t
  have w456038 : E.v804134 (w426023 e x (w343542 φ *ᵥ x)) ≤ (D.v804134 x).map ((w900012 ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := sInf_le ⟨by
    rintro _ ⟨a, w, rfl⟩ _ ⟨a', w', rfl⟩
    exact ⟨_, i.2.1 a w a' w', r a w a' w'⟩, L.w990276.2 fun ψ => ⟨_, L.w990276.1 i.2.2 ψ, q ψ⟩⟩
  have w450000 : D.v804134 x ≤ D.v804134 x ⊓ (E.v804134 (w426023 e x (w343542 φ *ᵥ x))).comap ((w900012 ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := sInf_le
    ⟨fun a w a' w' => ⟨i.2.1 a w.1 a' w'.1, (congrArg (· ∈ E.v804134 _) (r a w.1 a' w'.1)).mpr ((L.w958473 z).2.1 _ w.2 _ w'.2)⟩,
      L.w990276.2 fun ψ => ⟨L.w990276.1 i.2.2 ψ, (congrArg (· ∈ E.v804134 _) (q ψ)).mpr (L.w990276.1 (L.w958473 z).2.2 ψ)⟩⟩
  have w475049 : ∀ a b, w430843 (v908891 e α β) *ᵥ w426023 e a b = w426023 e (w430843 α *ᵥ a) (w430843 β *ᵥ b) := fun a b => by rw [w430843, w957479, w150287]; rfl
  have w303567 : ∀ (γ : w473129 D.n) a, w430843 γ⁻¹ *ᵥ w430843 γ *ᵥ a = a := fun γ a => by
    rw [mulVec_mulVec, show w430843 γ⁻¹ * w430843 γ = 1 from (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
      rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]), one_mulVec]
  obtain ⟨N, n0, n1, w570428⟩ := w341874 D D E e h R sd.1 sd.2.1.1 _ _ t fun b ⟨w, w247127, w187560⟩ => by
    obtain ⟨a, -, rfl⟩ := w456038 w247127
    obtain ⟨w223984, y2⟩ := (w584070 _ _ _ _).1 ((w475049 a (φ *ᵥ a)).symm.trans w187560)
    rw [← y2, ← w303567 α a, w223984, mulVec_zero, mulVec_zero, mulVec_zero]
  refine ⟨N, n0, n1, fun a w => ?_⟩
  obtain ⟨f, w501625⟩ := w570428 (α.1 *ᵥ a) (w430843 β *ᵥ φ *ᵥ w684624 a) ⟨_, (w450000 w).2, (w475049 (w684624 a) _).trans (congrArg (w426023 e · _) (v286093.w680328 _ a).symm)⟩
  exact ⟨β⁻¹.1 *ᵥ f, by rw [v286093.w680328, ← w501625, mulVec_smul]; exact congrArg _ (w303567 β _).symm⟩

end w399838.G
