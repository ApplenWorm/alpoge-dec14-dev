import P.M95602

set_option autoImplicit false
noncomputable section
namespace w810138.w645496.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem w118672 (h1 : v804937) (h5 : w311857) (w004267 : w973823) {𝔩 𝔫 : Lie g} {τ} (h : 𝔩 ≤ 𝔫) (n : w496948 𝔩 τ) (n' : w496948 𝔫 τ)
    (hw : v460018 𝔩 τ = v460018 𝔫 τ) {A} (hA : A ∈ 𝔫) : ∃ B ∈ 𝔩, w040329 τ * toR (A - B) = toR (A - B) * w040329 τ := by
  obtain ⟨-, q0, ⟨N, hN, d⟩, -⟩ := h5 g 𝔩 τ n
  obtain ⟨m, A', hm, e⟩ := v563462 A
  obtain ⟨B, w747348, w583709⟩ := d A'
  have s := mul_ne_zero (show (N : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hN.ne') hm
  have w462446 : ((N : ℚ) * m)⁻¹ • v886128 B ∈ 𝔩 := 𝔩.toSubmodule.smul_mem _ w747348
  have w630743 := ((h1 g).1 τ n.1).1
  refine ⟨_, w462446, (sub_eq_zero.1 (q0 _ (sub_mem_comm_iff.1 (((w004267 g 𝔫 τ n').2.2.2.1 𝔩 n).1.1 hw.ge
    ⟨w365572 n' (w990276 (sub_mem hA (h w462446))), ?_⟩)) fun Z w512847 => ?_)).symm⟩
  · generalize toR _ = C
    change w040329 τ * (w040329 τ * C - C * w040329 τ) + (w040329 τ * C - C * w040329 τ) * w040329 τ = 0
    linear_combination (norm := noncomm_ring) w630743 * C - C * w630743
  · rw [w395971]
    refine w947194 (fun Y hY => ?_) (w365572 n w512847)
    rw [← w229953, w378253, Rat.cast_eq_zero, ← smul_eq_zero_iff_right s, ← trace_smul,
      ← smul_mul_assoc, smul_sub, smul_inv_smul₀ s, mul_smul, ← e, w583709 Y hY]

theorem w123542 (h4 : w129794) {τ : w300491 g} (h : τ ∈ w499241 g) {C A} (hC : w040329 τ * toR C = toR C * w040329 τ)
    (hA : A ∈ v804134 τ) : A * C = C * A := by
  obtain ⟨𝔷, w617143, w020316⟩ := (h4 g).2.2.2.1 {C}
  exact (w617143 A).1 (((h4 g).2.2.2.2 τ h).2 𝔷 ((w020316 _).2 fun B hB => hB ▸ hC) hA) C rfl

theorem w002667 (h1 : v804937) (w252761 : w556393) (h4 : w129794) (h5 : w311857) (w004267 : w973823) (w754179 : w814132) (w206190 : w753698) : w914779 :=
    fun g τ hτ => by
  obtain ⟨m1, w066881⟩ := (h4 g).2.2.2.2 τ hτ
  have n := ((w206190 g τ).2.1 _ m1).1
  have w630743 := ((h1 g).1 τ hτ).1
  refine ⟨(h5 g _ τ n).2.2.1.imp fun N d => ⟨_, ⟨m1, fun A a B b => (v804134 τ).lie_mem a b⟩, d⟩,
    fun 𝔥 ⟨a1, a2⟩ => ?_, ((w754179 g _ τ).1 n).imp fun 𝔩 h => ⟨h.2.1, h.1, h.2.2.1⟩,
    fun 𝔩 h A => w118672 h1 h5 w004267 h.2.1 h.1.1 n h.2.2, fun 𝔫 p hm n' => ?_⟩
  · rw [sd, w457948, w457948, show w398963 𝔥 ⊓ v034485 τ = w398963 (v804134 τ) ⊓ v034485 τ from le_antisymm (fun Y hY => ⟨?_, hY.2⟩)
      (inf_le_inf_right _ (w627527 (w066881 𝔥 a1.2.2)))]
    have k : w040329 τ * Y - Y * w040329 τ ∈ w398963 (v804134 τ) := w934931 (P := (w398963 (v804134 τ)).comap (LinearMap.mulRight ℝ Y -
      LinearMap.mulLeft ℝ Y)) (fun A hA => w934931 (P := (w398963 (v804134 τ)).comap (LinearMap.mulLeft ℝ (toR A) -
        LinearMap.mulRight ℝ (toR A))) (fun B hB => by
          have := w990276 (a2 A hA B hB)
          rwa [w461544, w229953, w229953] at this) hY.1) a1.2.2
    have ha : w040329 τ * Y + Y * w040329 τ = 0 := hY.2
    have := w365572 n k
    rw [show w040329 τ * (w040329 τ * Y - Y * w040329 τ) - (w040329 τ * Y - Y * w040329 τ) * w040329 τ = -(4 • Y) by
      linear_combination (norm := noncomm_ring) 3 • (w630743 * Y) + Y * w630743 - 2 • (w040329 τ * ha), neg_mem_iff,
      ← Nat.cast_smul_eq_nsmul ℝ] at this
    exact ((w398963 _).smul_mem_iff (by simp)).1 this
  · obtain ⟨𝔩, l1, w079641, w166225, w285968⟩ := (w754179 g 𝔫 τ).1 n'
    refine le_antisymm l1 (fun A hA => (Submodule.span_le (p := 𝔩.toSubmodule)).2 ?_ (p hA)) ▸ w079641
    rintro _ ⟨A, hA, A', hA', rfl⟩
    obtain ⟨B, w747348, w583709⟩ := w118672 h1 h5 w004267 l1 w079641.1 n' w166225 hA'
    rw [show A * A' - A' * A = A * B - B * A by
      linear_combination (norm := noncomm_ring) w123542 h4 hτ w583709 (hm hA)]
    exact (𝔩.mem_normalizer_iff A).1 (w285968 hA) B w747348

theorem w817409 (h4 : w129794) (w206190 : w753698) (d1 : w514288) (w020316 : w230523.w749787) (w393090 : w167404) (w002667 : w914779) : w772326 := fun g c hc => by
  obtain ⟨κ, H⟩ := w393090 g c hc
  obtain ⟨b, Z⟩ := w020316 (w613553 g)
  obtain ⟨-, ⟨𝔰, s1, -⟩, -, w624511, w886459⟩ := h4 g
  refine ⟨(((b + 1 + 2) * b + b + 2) * b + κ + 2) * κ, fun 𝔩 τ N X r h d hX w942729 => ?_⟩
  obtain ⟨𝔢, e1, -⟩ := w624511 (v512875 (v804134 τ))
  obtain ⟨𝔷, w617143, -⟩ := w624511 (v512875 𝔢)
  obtain ⟨m1, -⟩ := w886459 τ r.1
  have e2 : ∀ A, A ∈ 𝔢 ↔ w040329 τ * toR A = toR A * w040329 τ := fun A => (e1 A).trans
    ⟨fun h => (w618419 (fun B hB => by rw [← w229953, h B hB, w229953]) m1.2.2).symm,
      fun h B hB => (w123542 h4 r.1 h hB).symm⟩
  have key : ∀ x ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule,
      ∀ y ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule, x * y - y * x ∈ 𝔩 := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    rw [show (a + b) * (a' + b') - (a' + b') * (a + b) = a * a' - a' * a by
      linear_combination (norm := noncomm_ring) (e1 b).1 hb.2.1 a' (h.2.1 ha') -
        (e1 b').1 hb'.2.1 a (h.2.1 ha) + (w617143 b).1 hb.2.2 b' hb'.2.1]
    exact 𝔩.lie_mem ha ha'
  let 𝔥 : Lie g := { 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule with
    lie_mem' := fun {x y} hx hy => Submodule.mem_sup_left (key x hx y hy) }
  have ad : w668408 𝔥 τ := ⟨r.1, fun x hx => (s1 x).1 (sup_le (a := 𝔩.toSubmodule)
    (b := (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule) (c := 𝔰.toSubmodule) (fun A hA => (s1 A).2 (h.1.1.2.1 A hA)) (fun A hA => hA.1) hx), w627527 (w431854 := 𝔥) (fun A hA => by
      obtain ⟨B, w747348, w583709⟩ := (w002667 g τ r.1).2.2.2.1 𝔩 h A hA
      have := sub_mem hA (h.2.1 w747348)
      exact Submodule.mem_sup.2 ⟨B, w747348, A - B, ⟨(s1 _).2 (m1.2.1 _ this), (e2 _).2 w583709, (w617143 _).2
        fun C hC => ((e1 C).1 hC _ this).symm⟩, add_sub_cancel _ _⟩) m1.2.2⟩
  have w214124 := N.cast_nonneg.trans hX
  have w838305 : 2 ≤ X + 2 := by linarith
  have x1 := one_le_two.trans w838305
  have w555256 := fun a => pow_nonneg (zero_le_one.trans x1) a
  have w097175 : ∀ {U : Set (v460876 g ℚ)} {y : ℝ} {a a' : ℕ}, w230523.v721114 U y → 0 ≤ y →
      y ≤ (X + 2) ^ a → a ≤ a' → w230523.v721114 U ((X + 2) ^ a') := fun h h0 h1 h2 =>
    (Z _ h0).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  replace w942729 : w230523.v721114 (v512875 𝔢) X := by
    convert w942729 using 1
    refine Set.ext fun A => (e2 A).trans ?_
    change _ ↔ -w040329 τ * toR A = toR A * -w040329 τ
    rw [neg_mul, mul_neg, neg_inj]
  have t1 : w230523.v721114 (v512875 𝔷) ((X + 2) ^ b) := by
    convert ((Z X w214124).2.2 𝔢.toSubmodule ⊥ w942729 fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (w617143 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have t2 : w230523.v721114 (v512875 𝔰) ((X + 2) ^ b) := by
    convert (Z X w214124).2.1 _ (d1 g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * v886128 _ + v886128 _ * A = 0
    rw [← zero_sub, w660840, w851439, show v886128 (0 : v460876 g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, w238469]
  have w823203 := w097175 ((Z _ (w555256 _)).2.2 𝔢.toSubmodule 𝔷.toSubmodule (w097175 (a := 1) w942729 w214124 (by linarith)
    (Nat.le_add_left 1 b)) (w097175 t1 (w555256 _) le_rfl b.le_succ)).2.1 (by positivity) (up w838305 (w555256 _) le_rfl b)
    (Nat.le_add_right _ b)
  have w748634 := w097175 ((Z _ (w555256 _)).2.2 𝔰.toSubmodule (𝔢 ⊓ 𝔷).toSubmodule (w097175 t2 (w555256 _) le_rfl
    (Nat.le_add_left b _)) w823203).2.1 (by positivity) (up w838305 (w555256 _) le_rfl b) (Nat.le_add_right _ κ)
  obtain ⟨N', w747348, w583709⟩ := (H 𝔥 τ ((w206190 g τ).2.1 𝔥 ad).1).2 _ (w555256 _) ((Z _ (w555256 _)).2.2 𝔩.toSubmodule
    (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule (w097175 ((H 𝔩 τ h.1.1).1 N r d) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ _)) w748634).1
  exact ⟨N', ⟨𝔥, ⟨ad, fun x hx y hy => h.2.1 (key x hx y hy)⟩, w747348⟩, w583709.trans (up w838305 (w555256 _) le_rfl κ)⟩

theorem shift (d1 : w514288) {M : ℕ} (hM : 0 < M) {τ : w300491 g} (h : τ ∈ w499241 g) (a : w613553 g → ℤ) :
    ∃ (c : w529675 g M) (ζ : ℂ), ζ ^ (8 * M ^ 2) = 1 ∧ (w456816 τ fun i => (a i : ℚ) / M) = ζ * w814753 M τ c := by
  obtain ⟨t1, t2⟩ := (d1 g).2 τ h
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have w064955 : (0 : ℤ) < M := Int.natCast_pos.2 hM
  obtain ⟨c, m, hc⟩ : ∃ (c : w529675 g M) (m : w613553 g → ℤ), ∀ i, ((c i : ℕ) : ℤ) = a i + M * m i :=
    ⟨fun i => ⟨(a i % M).toNat, (Int.toNat_lt (Int.emod_nonneg _ w064955.ne')).2 (Int.emod_lt_of_pos _ w064955)⟩,
      fun i => -(a i / M), fun i => by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ w064955.ne'), Int.emod_def]; ring⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, w230523.v407895 (-J (Fin g) ℤ) (w230523.w011396 m) (fun i => ((a i : ℚ) / M : ℚ)) = z / M :=
    ⟨m ⬝ᵥ (-J (Fin g) ℤ) *ᵥ a, by
      simp only [w230523.v407895, w230523.w011396, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div,
        mul_div_assoc, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]⟩
  have e1 : w230523.w221971 (z / M / 2) ^ (8 * M ^ 2) = 1 := by
    rw [w230523.w221971, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (4 * M * z)]
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    congr 1
    push_cast
    field_simp
    ring
  have e2 : w230523.w062698 (-J (Fin g) ℤ) (w230523.w011396 m) (w309952 τ) (fun i => ((a i : ℚ) / M : ℚ)) =
      w230523.w221971 (z / M / 2) * w814753 M τ c := by
    rw [w230523.w062698, hz, w814753, ← t2]
    congr 2
    ext i
    have : ((c i : ℕ) : ℝ) = a i + M * m i := by exact_mod_cast hc i
    simp [w230523.w011396, this, add_div, M0]
  rw [← t2]
  obtain p | p := t1.w443008 m <;> rw [p] at e2
  · exact ⟨c, _, e1, e2⟩
  · exact ⟨c, -_, (Even.neg_pow ⟨4 * M ^ 2, by ring⟩ _).trans e1, by rw [neg_mul, ← e2, Pi.neg_apply, neg_neg]⟩

theorem w748634 (h2 : v972529) (d1 : w514288) (f1 : w230523.w459039) : w276988 := fun g M c 𝒯 b hM => by
  classical
  have w561542 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (w529675 g M → w529675 g M)) ×ˢ
    Fintype.piFinset fun _ : w529675 g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, w560602⟩ := f1 k (w529675 g M × w529675 g M) (fun p => v455516 M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * w814753 M w.2 (w.1.1 p.2) / (w.1.2 p.1 * w814753 M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, w269957, v⟩ := m.val
      obtain ⟨π, ζ, w617143, -, w020316⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := w020316 τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff w561542.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 w838305 using fun c : w529675 g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (w814753 M τ c) = κ / s * (ξ c / ζ (f c) * w814753 M (v089970 γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using w617143 (f c)
        rw [w838305] at this
        rw [s2, show σ (w814753 M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), v089970 γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset w561542 _).2 (by rw [div_pow, x1, w617143, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [v455516, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero w269957 s0)]
  exact ⟨k₁, ⟨m.src, a1, a2 hζ, fun c₀ c => w560602 (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

end w810138.w645496.T
