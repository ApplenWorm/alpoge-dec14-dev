import P.M45429
import P.M44484
import P.M80999
import P.M92333

set_option autoImplicit false
noncomputable section
namespace w581521.w367924
open Matrix NumberField w581521.L w581521.w926680 w581521.w926680.A w581521.w926680.U w581521.w569026 w581521.w569026.w708367 w581521.w569026.w449706 Submodule
open w240050.w620167 (w347119)
open E.w344946 (w112261 w327887)
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w997872)
open NormedSpace (exp)
open scoped N.w931005

variable {D' D E : w063846} {K' K : Type} [Field K'] [Field K] [NumberField K'] [NumberField K] {ρ' : K' →+* w427199 D'.n ℚ} {ρ : K →+* w427199 D.n ℚ}
  {ω : K →+* w427199 E.n ℚ} {j : K' →+* K} {α : Matrix (Fin D.n) (Fin D'.n) ℚ} {ι : Matrix (Fin E.n) (Fin D'.n) ℚ} {N X N' X' : ℕ}
  {β : w427199 D'.n ℚ} {g : w427199 E.n ℚ}
theorem w244438 (b : w748115 D' E ι N X) (i : D'.v463352 D' β) (d : w921278 N' β) : w748115 D' E (ι * β) (N * N') X :=
  ⟨v481606 b.1 d, (rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 (v791575.1 i.1))).trans b.2.1, fun x => by
    rw [Matrix.mul_assoc, i.2.2.1, ← Matrix.mul_assoc, b.2.2.1, mulVec_mulVec, Matrix.mul_assoc], fun y m => by
    change w343542 (ι * β) *ᵥ y ∈ _
    rw [w932100, ← mulVec_mulVec]; exact b.2.2.2.1 _ (i.2.2.2 y m), b.2.2.2.2.1, b.2.2.2.2.2.trans (span_mono fun _ ⟨w, x, c, e⟩ =>
      ⟨w, β⁻¹ *ᵥ x, c, by rw [mulVec_mulVec _ (ι * β), Matrix.mul_assoc, w439204 i, Matrix.mul_one, e]⟩)⟩
theorem w430715 (b : w748115 D' E ι N X) (x : w060009 ι g β) (m : w093127 β ∈ w997872 D') : w093127 g ∈ w997872 E := by
  obtain ⟨k, w456038, w475049⟩ := w346857 (P := fun h => ∃ k ∈ w997872 E, ∀ v, k *ᵥ w343542 ι *ᵥ v = w343542 ι *ᵥ h *ᵥ v) ⟨1, w428869, by simp⟩
    (fun h u ⟨k, p, q⟩ => ⟨_, w745806 p (w535715 (w343542 ι *ᵥ u)), fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← w028914 (w904604 b.2.2.1 u), q]⟩) _ m
  refine (congrArg (· ∈ w997872 E) (show k = w343542 g from w246276 fun v => (w934931 (U := ⊤) (W := LinearMap.eqLocus k.mulVecLin (w343542 g).mulVecLin)).2 (fun v _ =>
    gen b (P := ((LinearMap.eqLocus k.mulVecLin (w343542 g).mulVecLin).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _))
      (fun w c u => ?_) v) w889875)).mp w456038
  change k *ᵥ w729349 _ = w343542 g *ᵥ w729349 _
  rw [w506176, x.v481252 c, ← w506176 w, ← w506176 w, mulVec_mulVec, ← w054344 w456038 (w234448 c), ← mulVec_mulVec, ← w506176 ι, w475049, ← w506176 ι, ← w506176 β]
  rfl
theorem w205928 (w : w264673) (z : w047011) (n : ℕ) : ∃ c, ∀ (D' E : w063846) ι X W y, v364617 n W D' → v364617 n W E → w748115 D' E ι 1 X → w581521.W.w467740 D' W y →
    w581521.W.w467740 E (W ^ c) (w039537 ι y) := by
  obtain ⟨c, p⟩ := w500071 w z n
  obtain ⟨d, q⟩ := w830975 w z n
  refine ⟨(n + c + 1) * d, fun D' E ι X W y o' o b s => ?_⟩
  obtain ⟨S, s1, s2, w624511⟩ := p D' W y (w277309 1) o' s (w287438 (M := 3) (one_mem _)).1 (w278755 (w328507 _) (one_le_two.trans o.2.2.2))
    (by simp [w039537, w277309])
  obtain ⟨A, rfl⟩ := w309456 b.1
  have m := b.2.2.2.1 y s.1.1
  rw [pow_mul]
  refine q E _ _ ((w343542 (w622489 A)).mulVecLin '' S) (o.mono (Nat.le_self_pow (by omega) W)) m ?_ ?_ ((span_image (w343542 (w622489 A)).mulVecLin).ge (mem_map_of_mem w624511))
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨⟨u, rfl⟩, t⟩ := s1 h
    refine ⟨⟨A *ᵥ u, (w454314 A u).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm))⟩, ?_⟩
    rw [← w564210] at t ⊢
    refine (le_mul_of_one_le_left (w842308 m _) (Nat.one_le_cast.2 (w951349 o'.2.1))).trans ((w715038 o'.2.1 o.2.1 b y _).trans_le ?_)
    rw [Nat.cast_pow]
    exact (w052607 o.v224196 (w548571 o.1 o.v224196) t (w842308 s.1.1 _)).trans (w487574 o.v224196 (Nat.le_succ _))
  · rintro _ ⟨a, h, rfl⟩ _ ⟨a', h', rfl⟩
    exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (w904604 b.2.2.1 a).symm).trans ((mulVec_mulVec _ _ _).symm.trans
      ((congrArg _ ((s2 a h).2 a' h')).trans (mulVec_zero _))))
variable (ω ι) in
def w829584 : Prop := Set.range w684624 = (span ℤ {v | ∃ (b : 𝓞 K) (x : w295602 D'.n ℤ), v = ω b *ᵥ ι *ᵥ w684624 x} : Set (w295602 E.n ℚ))
theorem w157523 (r : Set.range ω = w137743 E) (l : w829584 ω ι) (x : w060009 ι g β) {q : ℕ} (d : ∀ i k, (β i k).den ∣ q) : ∀ i k, (g i k).den ∣ q :=
  w502884 (fun x => l.le ⟨x, rfl⟩) (by
    rintro _ ⟨b, u, rfl⟩
    obtain ⟨y, e⟩ := w269440 d u
    rw [x.v481252 (r.le ⟨_, rfl⟩), ← mulVec_smul, ← mulVec_smul]
    exact l.ge (subset_span ⟨b, y, congrArg (_ *ᵥ ι *ᵥ ·) e.symm⟩))
theorem w578093 (r : Set.range ω = w137743 E) (l : w829584 ω ι) (x : w060009 ι g β) (d : w921278 N β) : w921278 N g :=
  d.imp fun _ k => ⟨k.1, k.2.1, w157523 r l x k.2.2⟩
variable (s : v699051 D') (r' : Set.range ρ' = w137743 D')
include s r'
theorem w007793 (r : Set.range ρ = w137743 D) (b : w748115 D' D α N X) (h : ∀ x, α * ρ' x = ρ (j x) * α) : w654880 ρ' ρ j α :=
  ⟨v857391.1 b.2.1, h, fun _ p => gen b fun w c x => by obtain ⟨f, rfl⟩ := r.ge c; exact p f x, fun t p =>
    let ⟨_, k⟩ := w708367.ext s (s := t) fun w c => by obtain ⟨f, rfl⟩ := r'.ge c; exact p f
    (k D α N X b).imp fun _ q => ⟨q.1, fun f => q.2.1 _ (r.le ⟨f, rfl⟩)⟩⟩
theorem w590595 (r : Set.range ρ = w137743 D) (b : w748115 D' D α N X) : ∃ j : K' →+* K, ∀ x, α * ρ' x = ρ (j x) * α :=
  have : Nonempty (Fin D'.n) := ⟨⟨0, w951349 s⟩⟩
  v602423 (v := 1) (fun z => one_ne_zero (v857391.1 b.2.1 (z.trans (mulVec_zero α).symm))) fun x => by
    obtain ⟨w, c, e⟩ := w810760 s b (r'.le ⟨x, rfl⟩)
    obtain ⟨f, rfl⟩ := r.ge c
    exact ⟨f, e⟩
variable (q : Set.range ω = w137743 E) (b : w748115 D' E ι N X) (h : ∀ x, ι * ρ' x = ω (j x) * ι)
include q b h
theorem v066965 (r : Set.range ρ = w137743 D) (a : w748115 D' D α N' X') (k : ∀ x, α * ρ' x = ρ (j x) * α) :
    ∃ η, E.v463352 D η ∧ η * ι = α ∧ ∀ f, η * ω f = ρ f * η := by
  have B := w007793 s r' q b h
  obtain ⟨η, e1, e2, rfl, w033666⟩ := w593362 B (w007793 s r' r a k)
  have c : ∀ f, ω f ∈ w137743 E := fun f => q.le ⟨f, rfl⟩
  have c' : ∀ f, ρ f ∈ w137743 D := fun f => r.le ⟨f, rfl⟩
  have m : ∀ x, η * ad E.L ℚ x = ad D.L ℚ (η *ᵥ x) * η := B.gen (LinearMap.eqLocus (mulLinearMap ℚ η ∘ₗ w447472 E.L ℚ)
    ((mulLinearMap ℚ).flip η ∘ₗ w447472 D.L ℚ ∘ₗ η.mulVecLin)) fun f u => show η * ad E.L ℚ _ = ad D.L ℚ (η *ᵥ _) * η by
      rw [w112261 (w327887.2 (c f)), mulVec_mulVec _ η, w033666, ← mulVec_mulVec, w112261 (w327887.2 (c' f)), ← Matrix.mul_assoc, w033666,
        Matrix.mul_assoc, Matrix.mul_assoc, mulVec_mulVec]
      refine congrArg _ (B.ext fun g => ?_)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (ω g), ← c g, Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc η, w033666, Matrix.mul_assoc,
        ← Matrix.mul_assoc η, a.2.2.1, ← Matrix.mul_assoc, c' g, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc η, w033666,
        Matrix.mul_assoc]
  refine ⟨η, ⟨v857391.2 e1, by simpa using e2, m, fun x p => ?_⟩, rfl, w033666⟩
  obtain ⟨v, -, rfl, -⟩ := w224524 (b.2.2.2.1 _ w347119) p
  refine (congrArg (· ∈ D.X) (w028914 (w904604 m v) _)).mpr (w421469 _ ?_)
  exact (congrArg (· ∈ D.X) ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) (w932100 η ι).symm))).mpr (a.2.2.2.1 _ w347119)
theorem w620623 (i : D'.v463352 D' β) (d : w921278 N' β) (c : ∀ w ∈ w137743 D', w * β = β * w) : ∃ g, E.v463352 E g ∧ w060009 ι g β :=
  (v066965 s r' q b h q (w244438 b i d) fun x => by rw [Matrix.mul_assoc, ← c _ (r'.le ⟨x, rfl⟩), ← Matrix.mul_assoc, h, Matrix.mul_assoc]).imp
    fun g p => ⟨p.1, p.2.1, fun w m => by obtain ⟨f, rfl⟩ := q.ge m; exact (p.2.2 f).symm⟩
theorem w441847 (l : w829584 ω ι) {M : ℕ} (m0 : 0 < M) (d : 3 ∣ M) : ∀ γ' ∈ D'.w499190 M, ∃ γ ∈ E.w499190 M, w277309 γ * ι = ι * w277309 γ' := fun γ m => by
  obtain ⟨i, B, e⟩ := w287438 m
  obtain ⟨g, g1, g2⟩ := w620623 s r' q b h i (w328507 _) (w489657 d m)
  obtain ⟨g', -, w731638⟩ := w620623 s r' q b h (w287438 (inv_mem m)).1 (w328507 _) (w489657 d (inv_mem m))
  have z : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨γ₁, p, rfl⟩ := w721927 (M := M) g1.2.2 (w060009.eq b (g2.mul w731638) .v122109 (w745033 γ).1) (w578093 q l w731638 (w328507 _))
    (w578093 q l ((g2.v121055 .v122109).smul (M : ℚ)⁻¹) (by rw [e, add_sub_cancel_left, inv_smul_smul₀ z]; exact w328507 B))
    (by rw [smul_inv_smul₀ z, add_sub_cancel])
  exact ⟨γ₁, p, g2.1⟩
theorem v117186 (l : w829584 ω ι) {t' l' t} {B : ℕ} (e : t * ι = ι * t') (f : w925012 D' B t' l') : ∃ l, w925012 E B t l ∧ l * ι = ι * l' := by
  obtain ⟨β, ⟨i, m, d⟩, f⟩ := f
  obtain ⟨g, g1, g2⟩ := w620623 s r' q b h i d (w344716 m)
  have u : g * t * g⁻¹ * g = g * t := by rw [Matrix.mul_assoc, mul_eq_one_comm.1 (w439204 g1), Matrix.mul_one]
  refine ⟨_, ⟨g, ⟨g1, w430715 b g2 m, w578093 q l g2 d⟩, u⟩, ?_⟩
  rw [← Matrix.mul_one l', ← w439204 i, ← Matrix.mul_assoc l', f, ← Matrix.mul_assoc ι, ← Matrix.mul_assoc ι, ← g2.1, Matrix.mul_assoc g ι,
    ← e, ← Matrix.mul_assoc g t]
  conv_rhs => rw [← u, Matrix.mul_assoc _ g, g2.1, Matrix.mul_assoc, Matrix.mul_assoc ι, w439204 i, Matrix.mul_one]
omit s r' q b h
theorem v236714 (w : w264673) (z : w047011) (w080424 : w818260) : w926680.w999565 := fun n => by
  classical
  obtain ⟨c, sp⟩ := w205928 w z n
  refine ⟨((n + 1) * n + 1) * (c + 1), fun D D' X l s s' k' => ?_⟩
  by_cases ne : ¬ ∃ α N, w748115 D' D α N X
  · exact ⟨∅, 1, 1, Nat.zero_le _, one_pos, Nat.one_le_pow _ _ (by omega), one_pos, (w951349 s).trans_le l,
      fun α N b => (ne ⟨α, N, b⟩).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨α₀, N₀, b₀⟩ := not_not.1 ne
  have l' : D'.n ≤ D.n := b₀.2.1.ge.trans (rank_le_height _)
  obtain ⟨K, _, _, _, ρ, r, w456038, w475049, w303567, w824431⟩ := w397363 s
  obtain ⟨K', _, _, -, ρ', r', w353047, -⟩ := w397363 s'
  have : Nonempty (Fin D'.n) := ⟨⟨0, w951349 s'⟩⟩
  have w136914 := Function.leftInverse_invFun ρ'.injective
  choose E ι Y ω e1 _ e2 w694113 w033666 w574061 w727708 using fun j : K' →+* K => E.w344946.v044035 s' (j ∘ Function.invFun ρ')
    (by rw [← ρ'.map_one, Function.comp, w136914, map_one]) fun a p a' p' => by
      obtain ⟨x, rfl⟩ := r'.ge p
      obtain ⟨x', rfl⟩ := r'.ge p'
      simp only [← map_add, ← map_mul, Function.comp, w136914 _, and_self]
  replace w574061 : ∀ j x, ι j * ρ' x = ω j (j x) * ι j := fun j x => by simpa only [Function.comp, w136914 _] using w574061 j _ (r'.le ⟨x, rfl⟩)
  obtain ⟨_, cd⟩ := w844287 K' K
  have w733626 : ∀ {a : ℤ}, |a| ≤ X → a.natAbs ≤ X + 2 := fun p => by rw [Int.abs_eq_natAbs] at p; omega
  have up : ∀ {W a b : ℕ}, a ≤ b → (W + 2) ^ a ≤ (W + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have u1 : ∀ W a : ℕ, W + 2 ≤ (W + 2) ^ (a + 1) := fun W a => Nat.le_self_pow (by omega) _
  have w780697 : ∀ W : ℕ, (W + 2) ^ ((n + 1) * n + 1) ≤ (W + 2) ^ (((n + 1) * n + 1) * (c + 1)) := fun W => up (Nat.le_mul_of_pos_right _ c.succ_pos)
  refine ⟨(Finset.univ.filter fun j => (E j).n = D.n).image fun j => ⟨E j, ι j⟩, (w825663 D.L ℤ).det.natAbs, D.n / D'.n,
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans (cd.trans (w353047.trans (l'.trans l)))), Int.natAbs_pos.2 w303567,
    (w733626 b₀.2.2.2.2.1).trans ((u1 _ _).trans (w780697 X)), Nat.div_pos l' (w951349 s'), (Nat.div_le_self _ _).trans l, fun α N b d => ?_, fun p m => ?_⟩
  · obtain ⟨j, hj⟩ := w590595 s' r' r b
    obtain ⟨η, i, rfl, t⟩ := v066965 s' r' (w033666 j) (e2 j) (w574061 j) r b hj
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, i.2.1⟩), η, i, rfl, w502884 (fun x => (w727708 j).le ⟨x, rfl⟩) ?_⟩
    rintro _ ⟨a, x, rfl⟩
    obtain ⟨y, e⟩ := w269440 d x
    obtain ⟨A, f⟩ := w824431 _ ((w825663 D.L ℤ).det.sign • a).isIntegral_coe
    refine ⟨A *ᵥ y, (w026011 (Int.castRingHom ℚ) A y).trans ((congrArg₂ _ f e).trans ?_)⟩
    rw [mulVec_mulVec _ η, t, ← mulVec_mulVec _ (ρ _) η, mulVec_mulVec _ η, map_zsmul (algebraMap _ K), smul_smul, Int.mul_sign_self, map_zsmul,
      smul_mulVec, mulVec_smul, Nat.cast_mul, mul_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul ℚ (Int.natAbs _)]
    rfl
  obtain ⟨j, m', rfl⟩ := Finset.mem_image.1 m
  replace m := (Finset.mem_filter.1 m').2
  have w223984 : ∀ B, |(w825663 (E j).L ℤ).det| ≤ ((X + B + 2) ^ ((n + 1) * n + 1) : ℕ) := fun B => (e2 j).2.2.2.2.1.trans (Nat.cast_le.2 ((w694113 j).trans
    ((Nat.pow_le_pow_left (Nat.mul_le_mul (w475049.trans ((Nat.pow_le_pow_left (w733626 b₀.2.2.2.2.1) _).trans (up (w456038.trans l)))) (w733626 k')) _).trans
      ((pow_mul (X + 2) (n + 1) _).ge.trans ((up ((Nat.mul_le_mul_left _ (m.trans_le l)).trans (Nat.le_succ _))).trans
        (Nat.pow_le_pow_left (by omega) _))))))
  rw [show D.n / D'.n = (E j).n / D'.n by rw [m]]
  refine ⟨e1 j, m, ⟨(e2 j).1, (e2 j).2.1, (e2 j).2.2.1, (e2 j).2.2.2.1, (w223984 0).trans (Nat.cast_le.2 (w780697 X)), (e2 j).2.2.2.2.2⟩,
    fun t' t B l₀ y x f e p => ?_, (w080424 _ D' _ 1 _ (e1 j) s' (e2 j)).imp fun J p => ⟨p.1, fun M k r z Δ a =>
      ⟨fun i => p.2.1 M M k _ a.pos.2.2.1 (w441847 s' r' (w033666 j) (e2 j) (w574061 j) (w727708 j) a.pos.2.1 a.pos.2.2.1) (a.w357546 i),
        fun M' k' f => p.2.2 M k r z Δ M' k' f a⟩⟩⟩
  obtain ⟨l₁, ⟨g, ⟨g1, g2, w731638⟩, w969539⟩, w120277⟩ := v117186 s' r' (w033666 j) (e2 j) (w574061 j) (w727708 j) (x 0).1 f
  have t := u1 (X + B) ((n + 1) * n)
  refine ⟨l₁, ⟨g, ⟨g1, g2, w278755 w731638 (le_trans (by omega) (w780697 _))⟩, w969539⟩, ?_, w871686 (sp D' _ _ _ _ y
    ⟨l'.trans l, s', k'.trans (Nat.cast_le.2 (by omega)), by omega⟩ ⟨m.trans_le l, e1 j, w223984 B, by omega⟩ (e2 j) (w871686 p (by omega)))
    ((pow_mul _ _ _).ge.trans (up (Nat.mul_le_mul_left _ c.le_succ)))⟩
  change w343542 l₁ *ᵥ w343542 (ι j) *ᵥ y = _
  rw [mulVec_mulVec, ← w932100, w120277, w932100, ← mulVec_mulVec]
  exact congrArg _ e

end w581521.w367924
