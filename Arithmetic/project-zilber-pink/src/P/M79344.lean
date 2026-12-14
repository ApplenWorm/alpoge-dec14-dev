import P.M82994
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.G
open Matrix Complex w810138 Filter Topology
open w810138.w468798 (w154094 w919917)
open w810138.w527224 (w488775 w385141 w889322 w416691 w411305 w678029 w869456 w387423 w419497 v481252 w046834 v968609)
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w196953.w454723 (F : w196953) (w605206 : w537219) (ms : w414082) (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ e : ℕ, ∀ (𝔮 : Lie (g + r)) a N,
    w869835 c a → w228282.w668408 𝔮 a → w117227 𝔮 N → ∃ (q : ℕ) (v₀ : w228282.w772616 g r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (w228282.w772616 g r ℚ)), 0 < q ∧
      q ≤ (N + 2) ^ e ∧ w488775 ((N + 2) ^ e : ℕ) v₀ ∧ w591806 𝔥.toSubmodule ((N + 2) ^ e) ∧ w591806 B ((N + 2) ^ e) ∧
      (∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B) ∧ (∀ A ∈ 𝔥, ∃ A' ∈ 𝔮, w769232 A' = A) ∧ (∀ b ∈ B, ∃ S, v602622 0 0 b S ∈ 𝔮) ∧
      ∀ T, w228282.w668408 𝔮 T → w810138.w668408 𝔥 (v918804 T) ∧ w340883 T - w292559 ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ w821985 ℝ B := by
  obtain ⟨e, ms⟩ := ms g r c hc
  refine ⟨e, fun 𝔮 a N red ad sz => ?_⟩
  obtain ⟨q, v₀, s₀, 𝔩, w087246, w105579, s1, v1, -, w391106, w247127, w187560, w888094, p1', -⟩ := ms 𝔮 a N red (F.w831843 ad) sz
  obtain ⟨p, d, w160042, w744651⟩ := F.w586492 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((s1.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have tr := fun T (h : w228282.w668408 𝔮 T) => (((F.w399601 g r _ (F.w399601 g r _ p).1).2.2.2 _ _ (w976639 d w391106)).2.2 T h.1).2.1 h
  obtain ⟨w881442, le, eq, -⟩ := (w605206 g r a ad.1).2.2.1 𝔩 (tr a ad).2.1 w247127
  have mem : ∀ A ∈ v918797 𝔩, ∀ v ∈ v527400 𝔩, _ ∈ 𝔮 := fun A hA v w573381 => w160042 A v 0 (w881442.1 A hA) ▸
    (w391106 _).1 (le ((((F.m1 g r).2.2.2 false _ _ _ w881442).1 _).2 ⟨0, fun _ => rfl, A, hA, v, w573381, 0, zero_mem _, rfl⟩))
  refine ⟨q, v₀, _, _, w087246, w105579, w507898.2 (by exact_mod_cast v1), w888094, p1', w881442.2.2.1,
    fun A hA => ⟨_, mem A hA 0 (zero_mem _), F.w913491 _ _ _ _⟩, fun b hb => ?_, fun T h => ?_⟩
  · have := mem 0 (zero_mem _) b hb
    rw [Matrix.zero_mul, sub_zero] at this
    exact ⟨_, this⟩
  · obtain ⟨t1, -, w823203, w748634⟩ := w744651 T h.1
    have := ((w605206 g r _ t1).2.1 _ _ _ w881442).1.1 ((congrArg (w228282.w668408 · _) (eq (w187560 ad))).mp (tr T h))
    rw [w823203, w748634] at this
    exact ⟨this.1, this.2.1⟩

theorem w425964 {T : w300491 (g + r)} {𝔥 𝔨 : Lie g} {B : Submodule ℚ (w228282.w772616 g r ℚ)} {ε : v460876 g ℚ} {e : v460876 g ℤ}
    {v₀ : w228282.w772616 g r ℤ} {q q₁ K : ℕ} (q0 : 0 < q) (w087246 : 0 < q₁) (K0 : 0 < K) (be : w488775 K e) (bv : w488775 K v₀)
    (he : v886128 e = (q₁ : ℚ) • ε) (s1 : w591806 𝔥.toSubmodule K) (s2 : w591806 B K) (e1 : ε * ε = ε)
    (e2 : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε) (w694113 : ∀ A ∈ 𝔥, A * ε = ε * A) (hb : ∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B)
    (hk : 𝔨.toSubmodule = 𝔥.toSubmodule.map (w250711 ε)) (sk : w522554 𝔨) (w221899 : ∀ b ∈ B, v602622 0 0 (ε * b) 0 ∈ w240665 (w941953 r) T)
    (w648164 : w292559 ℝ ε * w040329 (v918804 T) ∈ w398963 𝔨) (w573381 : w340883 T - w292559 ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ w821985 ℝ B)
    (w247127 : w810138.v460018 𝔨 (v918804 T) ⊆ w810138.v460018 (w810138.v804134 (v918804 T)) (v918804 T)) (w187560 : ∃ τ' ∈ w810138.v460018 𝔨 (v918804 T), τ' ≠ v918804 T) :
    v468098 (q₁ * q * ((Fintype.card (w613553 g) + 1) * (K * K))) T := by
  have w456038 : Fintype.card (w613553 g) * (K * K) ≤ (Fintype.card (w613553 g) + 1) * (K * K) := by gcongr; omega
  have w475049 : K ≤ (Fintype.card (w613553 g) + 1) * (K * K) := by nlinarith [Nat.le_mul_self K]
  generalize (Fintype.card (w613553 g) + 1) * (K * K) = Q at *
  have w828684 : 0 < Q := by omega
  have w303567 : Q ≤ q₁ * q * Q := Nat.le_mul_of_pos_left _ (by positivity)
  have w824431 : q * Q ≤ q₁ * q * Q := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ w087246
  have bs : ∀ {m n : Type} (c L : ℕ) (x : Matrix m n ℤ), w488775 L x → c ≤ q₁ * q * Q → L ≤ q₁ * q * Q →
      w488775 (((q₁ * q * Q : ℕ) : ℝ) ^ 2) ((c : ℤ) • x) := fun c L x h a b i j => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Int.norm_natCast, pow_two]
    exact mul_le_mul (by exact_mod_cast a) ((h i j).trans (by exact_mod_cast b)) (norm_nonneg _) (by positivity)
  have mp : ∀ {m n : Type} (c : ℕ) (x : Matrix m n ℤ), ((c : ℤ) • x).map (Int.cast : ℤ → ℚ) = (c : ℚ) • x.map Int.cast :=
    fun c x => by ext; simp
  have hE : v886128 (((q * Q : ℕ) : ℤ) • e) = ((q₁ * q * Q : ℕ) : ℚ) • ε := by
    rw [v886128, mp, show e.map _ = _ from he, smul_smul]; congr 1; push_cast; ring
  have hV : (((Q : ℕ) : ℤ) • (e * v₀)).map (Int.cast : ℤ → ℚ) =
      ((q₁ * q * Q : ℕ) : ℚ) • (ε * ((q : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) : w228282.w772616 g r ℚ) : w228282.w772616 g r ℚ) := by
    rw [mp, show (e * v₀).map (Int.cast : ℤ → ℚ) = v886128 e * v₀.map (Int.cast : ℤ → ℚ) from Matrix.map_mul (f := Int.castRingHom ℚ),
      he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1; push_cast; field_simp
  have w747348 := bs (q * Q) K e be w824431 (w475049.trans w303567)
  have w583709 := bs Q Q (e * v₀) (w006661 (w267958 be bv) (by exact_mod_cast w456038)) w303567 w303567
  have t1 := w200442 w087246 he be s1 (w456038.trans w303567)
  have t2 := w200442 w087246 he be s2 (w456038.trans w303567)
  have w314287 : 0 < q₁ * q * Q := by positivity
  generalize ((q * Q : ℕ) : ℤ) • e = E at *
  generalize ((Q : ℕ) : ℤ) • (e * v₀) = V at *
  generalize q₁ * q * Q = N at *
  have inj : Function.Injective (v886128 (g := g)) := Matrix.map_injective Int.cast_injective
  have w513829 : v886128 (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [v886128, J, one_apply]
  have hR : toR (v886128 E) = (N : ℝ) • w292559 ℝ ε := by rw [hE]; exact (w416185 _ _).trans (by rw [Rat.cast_natCast])
  refine ⟨E, 𝔨, B.map (w250711 ε), V, w314287, inj ?_, inj ?_, w747348, w583709, sk, hk ▸ t1, t2, fun A hA => ?_, ?_, ?_, ?_, w247127, w187560⟩
  · rw [w527224.G.w231131, ← Nat.cast_smul_eq_nsmul ℤ, show v886128 ((N : ℤ) • E) = (N : ℚ) • v886128 E from mp N E, hE,
      smul_mul_assoc, mul_smul_comm, e1]
  · rw [w527224.G.w231131, w527224.G.w231131, show v886128 Eᵀ = (v886128 E)ᵀ from rfl, hE, w513829, transpose_smul, smul_mul_assoc,
      mul_smul_comm, e2]
  · obtain ⟨A, hA', rfl⟩ := hk.le hA
    refine ⟨?_, ?_⟩
    · change _ * (ε * A) = N • (ε * A)
      rw [hE, smul_mul_assoc, ← mul_assoc, e1, Nat.cast_smul_eq_nsmul]
    · rintro _ ⟨b, h, rfl⟩
      refine ⟨_, hb A hA' b h, ?_⟩
      change ε * (A * b) = ε * A * (ε * b)
      rw [← Matrix.mul_assoc (ε * A), mul_assoc ε, w694113 A hA', ← mul_assoc, e1, Matrix.mul_assoc]
  · rintro _ ⟨b, h, rfl⟩
    refine ⟨?_, w221899 b h⟩
    change v886128 E * (ε * b) = N • (ε * b)
    rw [hE, Matrix.smul_mul, ← Matrix.mul_assoc, e1, Nat.cast_smul_eq_nsmul]
  · rw [hR, smul_mul_assoc]; exact Submodule.smul_mem _ _ w648164
  · rw [hR, show V.map (Int.cast : ℤ → ℝ) = w292559 ℝ (V.map Int.cast) by ext; simp, hV, w416185, w838420, Rat.cast_natCast,
      Matrix.smul_mul, ← smul_sub, ← Matrix.mul_sub]
    refine Submodule.smul_mem _ _ (w983115 (w250711 (w292559 ℝ ε)) _ (fun b h => ?_) _ w573381)
    change w292559 ℝ ε * w292559 ℝ b ∈ _
    rw [← w838420]; exact w756336 ⟨b, h, rfl⟩
theorem w677431 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : w591806 U N) (hN : N ≤ N') : w591806 U N' :=
  h.trans (Submodule.span_mono fun _ ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (by exact_mod_cast hN), z⟩)
theorem w596892 (N a b : ℕ) : ((N + 2) ^ a + 2) ^ b ≤ (N + 2) ^ ((a + 2) * b) := by
  rw [pow_mul, pow_add]
  have : 1 ≤ (N + 2) ^ a := Nat.one_le_pow _ _ (by omega)
  have h : 2 ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact Nat.pow_le_pow_left (by nlinarith) _

theorem w966172 (F : w196953) (w285968 : w129794) (w924829 : w311857) (w497427 : w973823) (w605206 : w537219) (ms : w414082) (w245487 : w209466) (w811750 : w690693) (g r : ℕ) {c₀ : ℝ}
    (hc : 0 < c₀) : ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 (g + r)) π 𝒯 (R : G) (N : ℕ), w029817 ρ π 𝒯 →
    (w154094 ℚ (ρ true R) - 1) * (w154094 ℚ (ρ true R) - 1) = 0 → w238469 (w154094 ℚ (ρ true R) - 1) → w769232 (w154094 ℚ (ρ true R) - 1) ≠ 0 →
    ∀ a ∈ 𝒯, (∀ j, w869835 c₀ (a j)) → w117227 (w902915 ⊥ (v381367 a)) N → (∀ T ∈ 𝒯, w228282.w668408 (w902915 ⊥ (v381367 a)) (v381367 T)) → ∀ s ∈ 𝒯,
    (∀ γ, w154094 ℚ (ρ true (γ * R * γ⁻¹)) - 1 ∈ w902915 (w941953 r) (s true)) → ∃ N' ≤ (N + 2) ^ c, v468098 N' (s true) := by
  obtain ⟨c₁, w314679⟩ := F.w314679 w245487 g r hc
  obtain ⟨c₂, w454723⟩ := F.w454723 w605206 ms g r hc
  obtain ⟨c₃, w720176⟩ := w649658 F.l1 w811750 g
  obtain ⟨c₄, w951349⟩ := w876484 (Fintype.card (w613553 g) + 1) (((c₁ + 2) * c₂ + 2) * (c₃ + 1) * 4)
  refine ⟨c₄, fun G _ ρ π 𝒯 R N D r1 r2 w080042 a ha red sz ad s hs nu => ?_⟩
  have m := D.mem
  obtain ⟨𝔮, w617143, w020316, w209388, w574720⟩ := w314679 a N red sz
  have w564880 : ∀ T ∈ 𝒯, w228282.w668408 𝔮 (T true) := fun T h =>
    ⟨m T h _, fun A hA => (w765809.1 (w209388 hA)).2, w121806 w020316 (w574720 T (m T h) (ad T h))⟩
  obtain ⟨q, v₀, 𝔥, B, q0, w087246, bv, s1, s2, hb, h1, h2, h3⟩ := w454723 𝔮 _ _ (red true) (w564880 a ha) w617143
  have w464246 : ∀ γ δ, w919917 ℚ (ρ true γ) (w154094 ℚ (ρ true δ) - 1) = w154094 ℚ (ρ true (γ * δ * γ⁻¹)) - 1 := fun γ δ => by
    rw [w362404, map_mul, map_mul, map_inv]
  have w153357 : ∀ δ, w769232 (w154094 ℚ (ρ true δ) - 1) = w154094 ℚ (π true δ) - 1 := fun δ => by
    rw [w392626, w594174, w154094, w154094, (D.w462907 true δ).2]; rfl
  have w794211 : ∀ γ, w642604 0 (w154094 ℚ (ρ true (γ * R * γ⁻¹)) - 1) := fun γ => w464246 γ R ▸ w642604.w691908
    ⟨r2, by rw [sub_mul, w862482 (D.w462907 true R).1]; simp⟩ (D.w462907 true γ).1
  have w838305 : ∀ γ, (w154094 ℚ (π true (γ * R * γ⁻¹)) - 1) * (w154094 ℚ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← w153357, ← w987482 (w794211 γ) (w794211 γ), ← w464246, ← w501556, r1, w999405]; rfl
  have w066151 : ∀ γ, (w154094 ℝ (π true (γ * R * γ⁻¹)) - 1) * (w154094 ℝ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← w568881, ← w838420, w838305, w884746]
  have xs : ∀ γ, w238469 (w154094 ℚ (π true (γ * R * γ⁻¹)) - 1) := fun γ => by
    obtain ⟨_, _, h, -⟩ := F.w082227 (w794211 γ)
    rwa [w153357] at h
  obtain ⟨𝒰, u1, w780697⟩ := w318008 D.pure R w838305 xs
  have w874362 : ∀ T ∈ 𝒯, w040329 (v918804 (T true)) ∈ w398963 (w810138.v804134 (v918804 (a true))) := fun T h =>
    w966932 (w121806 (le_sup_left.trans (F.w455082 w285968 (m a ha _) w643279)) (w574720 T (m T h) (ad T h))) (F.w719554 (m T h _))
  have ja : ∀ δ, w919917 ℝ (π true δ) (w040329 (v918804 (a true))) ∈ w398963 (w810138.v804134 (v918804 (a true))) := fun δ => by
    have := w874362 _ (D.w006465 δ a ha)
    rwa [F.w628050 (m a ha _) (D.w462907 true δ).1 (D.w462907 true δ).2, (w982188 F.w079641 _ (τ := v918804 _) (m a ha _).2).2] at this
  have w173738 : w810138.w496948 𝒰 (v918804 (a true)) := w780697 _ ⟨a, ha, rfl⟩
  have w131407 : w810138.w496948 𝒰 (v918804 (s true)) := w780697 _ ⟨s, hs, rfl⟩
  obtain ⟨ε, 𝔨, E, w456038, w475049, w694113, w033666, hk, sk, w648164, w247127⟩ := w130066 F.l1 w285968 w924829 w497427 u1 (by rintro _ ⟨γ, rfl⟩; exact w838305 γ) w173738 w131407
    (by rintro _ ⟨γ, rfl⟩
        refine w225675 w285968 w173738.1 (w446195 ?_)
        rw [w568881, (w755921 (w066151 γ) _).1, ← map_inv]; exact sub_mem (ja _) (ja _))
    (by rintro _ ⟨γ, rfl⟩; have := F.w797543 w285968 (m s hs _) w318180 (nu γ); rwa [w153357] at this) (w874362 s hs) (h3 _ (w564880 a ha)).1
    fun A hA => by obtain ⟨A', x, rfl⟩ := h1 A hA; exact F.w797543 w285968 (m a ha _) w643279 (w209388 x)
  obtain ⟨q₁, e, p0, p1, be, he⟩ := w720176 𝔥 _ _ ε (h3 _ (w564880 a ha)).1 (w677431 s1 (w596892 N c₁ c₂)) E.idem E.adj w694113 w033666
  have K1 := w596892 N ((c₁ + 2) * c₂) (c₃ + 1)
  have K2 := (Nat.pow_le_pow_right (n := (N + 2) ^ ((c₁ + 2) * c₂) + 2) (by omega) (Nat.le_succ c₃)).trans K1
  have w513889 := (w596892 N c₁ c₂).trans ((Nat.le_add_right _ 2).trans ((Nat.le_self_pow (Nat.succ_ne_zero c₃) _).trans K1))
  have w961996 := w951349 N
  rw [pow_mul] at w961996
  have K0 : 0 < (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) := by positivity
  generalize (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) = K at K1 K2 w513889 w961996 K0
  refine ⟨_, le_trans ?_ w961996, w425964 q0 p0 K0 (w006661 be (Nat.cast_le.2 K2)) (w006661 bv (Nat.cast_le.2 w513889)) he
    (w677431 s1 w513889) (w677431 s2 w513889) E.idem E.adj w694113 hb hk sk (fun b h => ?_) w648164 (h3 _ (w564880 s hs)).2 w247127 ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (p1.trans K2) (w087246.trans w513889))).trans_eq (by ring)
  · obtain ⟨b₁, w223984, y2⟩ := v989340 F.l1 w173738 (fun x hx => hb x (w456038 hx))
      (fun w hw => w305865 (U := 𝔥.toSubmodule) hb _ (h3 _ (w564880 a ha)).1.2.2 _ (w756336 hw)) b h
    have w501625 := E.kill _ (w292559 ℝ (b - b₁)) fun x hx => by rw [← w838420, y2 x hx, w884746]
    have w822701 : w292559 ℝ ε * w292559 ℝ b₁ - w292559 ℝ b₁ = 0 := w476797 (w250711 (w292559 ℝ ε) - LinearMap.id) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change w292559 ℝ ε * w292559 ℝ (x * w) - w292559 ℝ (x * w) = 0
      rw [w838420, ← Matrix.mul_assoc, E.unit (w292559 ℝ x) (w646576 hx), sub_self]) b₁ w223984
    rw [w230349, Matrix.mul_sub, sub_eq_zero.1 w822701, ← w838420, sub_eq_zero] at w501625
    rw [w337954 w501625]
    have z0 : v602622 0 0 (0 : w228282.w772616 g r ℚ) 0 = 0 := by simpa using (F.w244611 (-1) 0 0 (0 : w228282.w772616 g r ℚ) 0 0 0).symm
    let f : w228282.w772616 g r ℚ →ₗ[ℚ] v460876 (g + r) ℚ := ⟨⟨fun v => v602622 0 0 v 0, fun v v' => by
      simpa using (F.w244611 1 0 0 v v' 0 0).symm⟩, fun t v => by simpa [z0] using (F.w244611 t 0 0 0 v 0 0).symm⟩
    refine (Submodule.span_le (p := (w240665 (w941953 r) (s true)).toSubmodule.comap f)).2 ?_ w223984
    rintro _ ⟨x, hx, w, hw, rfl⟩
    refine (Submodule.span_le (p := (w240665 (w941953 r) (s true)).toSubmodule.comap (f ∘ₗ w566685 w))).2 ?_ (u1.le hx)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨S, t1⟩ := h2 w hw
    obtain ⟨S', t2⟩ := F.w557232 (m a ha _) (w209388 t1)
    have w597550 := w672810 F D w318180 hs a ha
    have w823203 := neg_mem (w960584.1 (sup_le ((F.w842896 w597550.1 w597550.2.1).1 w597550) (w163321 _) t2) _ fun δ => by
      rw [w464246 δ (γ * R * γ⁻¹), show δ * (γ * R * γ⁻¹) * δ⁻¹ = δ * γ * R * (δ * γ)⁻¹ by group]; exact nu _) 1
    obtain ⟨v, S'', -, -, w748634⟩ := F.w082227 (w794211 γ)
    rw [map_one, w903492, neg_sub, w748634, w153357, F.w474558 _ _ _ _ _ _ (xs γ) w770359] at w823203
    simp only [mul_zero, zero_mul, sub_zero, Matrix.zero_mul, zero_smul, add_zero, neg_zero] at w823203
    obtain ⟨_, w874698⟩ := F.w557232 (m s hs _) w823203
    exact F.w566400 (m s hs _) w874698
  · obtain ⟨w223984, y2⟩ := w982188 F.w079641 (π true (1 * R * 1⁻¹)) w131407.1
    have w501625 : w154094 ℝ (π true (1 * R * 1⁻¹)) - 1 ∈ w398963 𝒰 := w568881 (K := ℝ) _ ▸ w646576 (u1.ge (Submodule.subset_span ⟨1, rfl⟩))
    have w822701 := neg_mem (w480038 w131407.2.2 _ w501625)
    rw [neg_sub] at w822701
    refine ⟨_, ⟨w223984, w627527 w475049 (w446195 ?_)⟩, fun h => w080042 ?_⟩
    · rw [y2, (w755921 (w066151 1) _).2]
      exact add_mem (nsmul_mem w822701 2) (w001658 (fun _ a _ b => w922871 a b) _ w501625 _ w822701)
    · rw [h, w919917] at y2
      have w372155 := (w246079 F.l1 w131407.1 (z := w154094 ℝ (π true (1 * R * 1⁻¹)) - 1) (by
        have i := w428556 (R := ℝ) (π true (1 * R * 1⁻¹))
        generalize w154094 ℝ (π true (1 * R * 1⁻¹))⁻¹ = t' at y2 i
        generalize w154094 ℝ (π true (1 * R * 1⁻¹)) = t at y2 i
        linear_combination (norm := noncomm_ring) -(y2 * t) - t * w040329 (v918804 (s true)) * i)).2 (by
          rw [eq_neg_of_add_eq_zero_left (w275349 w285968 w131407.2.1 w501625), neg_mul, mul_assoc (J (Fin g) ℝ), w066151]; simp)
      rw [← w568881, ← w884746] at w372155
      rw [w153357]; simpa using w337954 w372155

theorem w078063 (F : w196953) (w285968 : w129794) (w924829 : w311857) (w497427 : w973823) (red : w883958) (w605206 : w537219) (ms : w414082) (w245487 : w209466) (w811750 : w690693) : w576479 :=
  fun g r => by
  obtain ⟨c₀, hc, red⟩ := red g
  obtain ⟨c, e0⟩ := w966172 F w285968 w924829 w497427 w605206 ms w245487 w811750 g r hc
  refine ⟨c, fun G _ ρ π 𝒯 R N D r1 r2 w080042 a ha sz ad s hs nu => ?_⟩
  choose α hα hr using fun j => (F.w894543 g r).2.2.2.2.2.2 c₀ red (a j) (D.mem a ha j)
  obtain ⟨π', D'⟩ := F.w267680 D hα
  obtain ⟨δ, d1, -, -, w485701⟩ := F.w263080 hα
  have c := F.w980762 (𝔲 := ⊥) (F.w750750 (D.mem a ha)).1 d1
  rw [w485701 a (D.mem a ha)] at c
  have e : ∀ x : w467740 (g + r), v886128 (x.1 - 1) = w154094 ℚ x - 1 := fun x => by
    have := map_sub (Int.castRingHom ℚ).mapMatrix x.1 1
    rw [map_one] at this; exact this
  have w794211 : w642604 0 (w154094 ℚ (ρ true R) - 1) := ⟨by
    have h := congrArg (Int.castRingHom ℚ).mapMatrix r2
    rw [map_add, map_mul, map_mul, map_zero, show (Int.castRingHom ℚ).mapMatrix (J _ ℤ) = J _ ℚ by
      ext (i | i) (j | j) <;> simp [J, one_apply]] at h
    rw [← e]; exact h, by rw [sub_mul, w862482 (D.w462907 true R).1]; simp⟩
  obtain ⟨N', n1, w570428⟩ := e0 G _ π' _ R N D' (by
      rw [w478986, ← w362404, ← w501556, ← e, ← w527224.G.w231131, r1, show v886128 0 = 0 from Matrix.map_zero _ Int.cast_zero,
        w999405]) (by rw [w478986, ← w362404]; exact w929157 _ _ w794211.1) (fun h => w080042 (by
      obtain ⟨α₀, e0⟩ := F.w618179 (hα true)
      rw [w478986, ← w362404, w165835 w794211 (hα true) e0] at h
      have := congrArg (w919917 ℚ α₀⁻¹) h
      rw [w195912, w999405, ← e] at this
      rw [← sub_eq_zero, ← w594174 (r := r)]
      ext i j
      exact Int.cast_eq_zero.1 (congrFun (congrFun this i) j))) _ ⟨a, ha, rfl⟩ hr ((F.v159054 d1 c).1 _ sz)
    (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (w228282.w668408 _) (w485701 P (D.mem P hP))).mp (((F.v159054 d1 c).2 _).2 (ad P hP)))
    _ ⟨s, hs, rfl⟩ fun γ => by
      rw [w478986, ← w362404]
      refine (w998303 (F.w980762 (D.mem s hs true) (hα true)) _).1 (F.w831031 (D.mem s hs true) w318180
        (w294847.2 ⟨0, ?_⟩) (e _ ▸ nu γ))
      rw [map_mul, map_mul, map_inv, ← w362404]; exact w794211.w691908 (D.w462907 true γ).1
  exact ⟨α true, N', hα true, by exact_mod_cast n1, w570428⟩

end w228282.w642562.G
