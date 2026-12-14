import P.M94371
import P.M64599

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w786757
open Matrix w581521.L w581521.w476069 w581521.LT.A w380013 w380013.K w380013.A Complex IsLocalRing
open w692049 (w555103)
open v011509 (v157470 w150603)
open w933418 (v083616 v159054 w940399)
variable {D : w063846} {l p : ℕ} {𝔱 T : w508236 D.n} {H : w555103 D.n l} {P : w427199 D.n ℂ} {k : Fin D.n} {θ : w427199 D.n ℚ}

theorem w124005 (x) : v337716 (w933418.v159054 θ x) = v083616 θ *ᵥ v337716 x := funext fun i => by simp [v083616, w933418.v159054, v337716, mulVec, dotProduct]
theorem w661288 {u x} (h : x ∈ w757551 H) : w150603 H u *ᵥ x = x := funext fun i => by
  by_cases e : H.wt i = 0
  · simp [w150603, mulVec_diagonal, e, v011509.w378349]
  · simp [w150603, mulVec_diagonal, h i e]
theorem w865829 {n} : Function.Injective (v083616 (n := n)) := Matrix.map_injective Rat.cast_injective
theorem w782656 {R ι : Type} [CommRing R] (s : Finset ι) (ζ : ι → Rˣ) (ν : ι → Fin l → ℤ) (w) :
    v157470 (fun k => ∏ o ∈ s, ζ o ^ ν o k) w = ∏ o ∈ s, ζ o ^ (w ⬝ᵥ ν o) := by
  simp only [v157470, ← Finset.prod_zpow]
  exact Finset.prod_comm.trans (Finset.prod_congr rfl fun o _ => v011509.w232163 (ν o) w (ζ o))
theorem w558391.w456816 {s op m ν h u w366876} (d : w558391 D 𝔱 H P) (r : w929075 H s op m ν h) (w557745 : ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, w287700 P σ a k)
    (f : H.wt k ≠ 0) (hT : v015092 T = Submodule.span ℂ {v | ∃ o ∈ s, v = P *ᵥ h o ∨ v = P *ᵥ w779527 o ∨ v = P *ᵥ w779527 (op o)})
    (a : v083616 θ * P = P * w150603 H u) (z : ∀ a σ, w287700 P σ a k → H.wt a ⬝ᵥ w366876 = 0)
    (b : ∀ w, (∀ (σ : w509195) V, w847231 H H (P⁻¹ * P.map σ) V → (w ᵥ* V) ⬝ᵥ w366876 = 0) → v157470 u w = 1) :
    v157470 u (H.wt k) = 1 ∧ (∀ g ∈ U H ⊤ {v | ∃ a σ, w287700 P σ a k ∧ H.wt a = v}, Commute (w150603 H u) g) ∧ (∀ x ∈ D.v460018 T D.y₀, w933418.v159054 θ x = x) ∧
      ∀ r M α, w933418.w788159 D r M T α → Commute α θ := by
  have w617143 : ∀ (σ : w509195) V, w847231 H H (P⁻¹ * P.map σ) V → ∀ a τ, w287700 P τ a k → H.wt a ⬝ᵥ V *ᵥ w366876 = 0 := fun σ V w a τ e => by
    obtain ⟨j, c⟩ := (d.sj σ).row a
    rw [← w.v580090 c, z j _ (d.w894178 (d.w349797 c ((d.sj σ).w369883 c ((d.sj τ).w312908 e f))) e f)]
  have w020316 : ∀ a, (∃ τ, w287700 P τ a k) → v157470 u (H.wt a) = 1 := fun a ⟨τ, e⟩ => b _ fun σ V w => by rw [← dotProduct_mulVec, w617143 σ V w a τ e]
  have sp : ∀ W : Submodule ℂ (w295602 D.n ℂ), (∀ x ∈ w757551 H, P *ᵥ x ∈ W) → (∀ a, (∃ τ, w287700 P τ a k) → P *ᵥ w779527 a ∈ W) → v015092 T ≤ W := fun W c e =>
    hT ▸ Submodule.span_le.2 (by
      rintro _ ⟨o, u, rfl | rfl | rfl⟩
      exacts [c _ (r.co o).1, e _ ((w557745 _).1 ⟨o, u, .inl rfl⟩), e _ ((w557745 _).1 ⟨o, u, .inr rfl⟩)])
  have fx : ∀ x ∈ w757551 H, v083616 θ *ᵥ P *ᵥ x = P *ᵥ x := fun x c => by rw [mulVec_mulVec, a, ← mulVec_mulVec, w661288 c]
  refine ⟨w020316 k ⟨_, d.w094304 (σ := .refl ℂ) rfl⟩, fun g => v011509.w378753 (Commute.one_right _) (fun i _ ⟨c, τ, e, v⟩ x _ => ?_) fun _ _ => Commute.mul_right,
    fun x c => w369817 ?_, fun _ _ α ⟨⟨j, hk⟩, _, _, c⟩ => w865829 ?_⟩
  · exact (v011509.w971572 u i x).trans (by rw [← v, w020316 c ⟨τ, e⟩, Units.val_one, one_mul])
  · have := sp (LinearMap.eqLocus (v083616 θ).mulVecLin LinearMap.id) fx (fun a' e => show v083616 θ *ᵥ _ = P *ᵥ _ by
      rw [mulVec_mulVec, a, ← mulVec_mulVec, w150603, v011509.w665387, w020316 a' e, Units.val_one, one_smul]) (M.w318149 c.2)
    have t := fx _ (d.w032096 (M.w318149 d.w641148.1.2.2))
    rw [d.w830936] at t
    rw [show v337716 (x - D.y₀) = v337716 x - v337716 D.y₀ from funext fun i => ofReal_sub _ _] at this
    rw [w124005, ← sub_left_inj (a := v337716 D.y₀)]
    exact (by rw [mulVec_sub, t] : _ = v083616 θ *ᵥ (v337716 x - v337716 D.y₀)).trans this
  · have k : P⁻¹ * (v083616 α * P) * w150603 H u = w150603 H u * (P⁻¹ * (v083616 α * P)) := w748279.2 fun i j e => by
      rw [← sub_add_cancel (H.wt i) (H.wt j), v011509.w679042, b (H.wt i - H.wt j) fun σ V w => ?_, one_mul]
      obtain ⟨y, co⟩ := v819051 d.σ (V *ᵥ w366876)
      have t := sp (LinearMap.ker (B D.L (P *ᵥ y))) (fun x c => show B D.L _ _ = 0 by rw [← d.v858588, w071410 d.σ co.1 c, mulVec_zero])
        fun a ⟨τ, e⟩ => show B D.L _ _ = 0 by rw [← d.v858588, w440546 co.1, co.2, w617143 σ V w a τ e, Int.cast_zero, zero_smul, mulVec_zero]
      have t2 : v083616 α *ᵥ P *ᵥ y = P *ᵥ y := M.w121806 (𝔱 := LinearMap.eqLocus α.mulVecLin LinearMap.id)
        (W := LinearMap.eqLocus (v083616 α).mulVecLin LinearMap.id) (fun t b =>
          funext fun i => ((Rat.castHom ℂ).map_mulVec α t i).symm.trans (congrArg _ (congrFun b i))) (w101330.2 fun φ => c _ fun x v => by
            rw [w605519, ← M.w423360, ← LT.w953561, ← w532108, v365672, show B D.L _ _ = 0 from t (M.w451526 v), neg_zero]
            exact funext fun _ => neg_eq_zero.2 (map_zero φ))
      have w823203 := w842970.1 ((d.v858588.v308409 d.r).mul ((w018430 hk).mul d.v858588)) y
      rw [← mulVec_mulVec, ← mulVec_mulVec, t2, d.v836415, w654254 co.1] at w823203
      have := w748279.1 w823203 i j e
      rw [← dotProduct_mulVec, sub_dotProduct, sub_eq_zero]
      exact Int.cast_injective (((co.2 i).symm.trans this.symm).trans (co.2 j))
    have e : v083616 θ = P * w150603 H u * P⁻¹ := by rw [← a, mul_assoc, d.r, mul_one]
    rw [w728465, w728465, e]
    linear_combination (norm := noncomm_ring) P * k * P⁻¹ - d.r * v083616 α * P * w150603 H u * P⁻¹ + P * w150603 H u * P⁻¹ * v083616 α * d.r

theorem w751526 {F : Type} [Field F] (h : p.Prime) (z : (p : F) = 0) {m : ℤ} (a : m ≠ 0) (b : m.natAbs < p) : (m : F) ≠ 0 := fun e => by
  obtain ⟨x, y, t⟩ := (Int.isCoprime_iff_gcd_eq_one.2 (Nat.coprime_of_lt_prime (Int.natAbs_ne_zero.2 a) b h) : IsCoprime (p : ℤ) m).map
    (Int.castRingHom F)
  simp [z, e] at t
theorem w917188 {ι : Type} [Fintype ι] (v : ι → Fin l → ℤ) : ∃ ν c, ∀ i, v i ≠ 0 → ∀ (F : Type) [Field F] (p : ℕ), p.Prime → c < p → (p : F) = 0 →
    (2 : F) ^ (v i ⬝ᵥ ν) ≠ 1 := by
  obtain ⟨ν, h⟩ := w476069.gen (fun i : {i // v i ≠ 0} => v i.1) fun i => i.2
  obtain ⟨c, g⟩ := Finite.exists_le fun i => ((2 : ℤ) ^ (v i ⬝ᵥ ν).natAbs - 1).natAbs
  refine ⟨ν, c, fun i a F _ p b d z e => w751526 b z (sub_ne_zero.2 (one_lt_pow₀ one_lt_two (Int.natAbs_ne_zero.2 (h ⟨i, a⟩))).ne') ((g i).trans_lt d) ?_⟩
  rcases (v i ⬝ᵥ ν).natAbs_eq with t | t <;> rw [t] at e <;> simpa [sub_eq_zero, -Nat.cast_natAbs] using e
variable (w : w460388) (e : Loc p)
include w
theorem w620971 {a : e.W} : residue e.W a = 0 ↔ (p : e.W) ∣ a := by
  rw [residue_eq_zero_iff, ← eq_maximalIdeal (w788783 w e).2.2.1]; exact Ideal.mem_span_singleton
theorem w045275 {a b : e.W} : residue e.W a = residue e.W b ↔ (p : e.W) ∣ a - b := by rw [← w620971 w, map_sub, sub_eq_zero]
theorem w814979 {a b : e.W} (h : residue e.W a = residue e.W b) : residue e.W (e.w836620 a) = residue e.W (e.w836620 b) :=
  (w045275 w e).2 (map_sub e.w836620 a b ▸ w669836 e.w836620 ((w045275 w e).1 h))
theorem w231730 : (p : ResidueField e.W) = 0 := (map_natCast (residue e.W) p).symm.trans ((w620971 w e).2 dvd_rfl)
theorem w373856 (k : w586316) (l : 2 < p) (t : e.Wˣ) (η : ℤˣ) (a : e.w836620 t = (t ^ (η : ℤ)).1) (b : residue e.W t ^ 4 ≠ 1) : ∃ d, e.w836620 d = d ∧
    ∀ d' s, e.w836620 d' = d' → residue e.W d' = residue e.W d → s ^ 2 = w665339 e d' → ∃ (z ζ : e.Wˣ) (ε : ℤˣ), w665339 e z = s ∧
      w665339 e ζ = (1 + s) / (1 - s) ∧ residue e.W ζ = residue e.W t ^ (ε : ℤ) ∧ e.w836620 ζ = (ζ ^ (η : ℤ)).1 := by
  have two : (2 : ResidueField e.W) ≠ 0 := by simpa using w751526 e.v.hp.1 (w231730 w e) two_ne_zero l
  have t0 := (t.isUnit.map (residue e.W)).ne_zero
  have t1 : residue e.W t - 1 ≠ 0 := fun z => b (by rw [sub_eq_zero.1 z, one_pow])
  have t2 : residue e.W t + 1 ≠ 0 := fun z => b (by rw [eq_neg_of_add_eq_zero_left z]; norm_num)
  obtain ⟨c, hc⟩ := (residue_ne_zero_iff_isUnit (t.1 + 1)).1 (by simpa using t2)
  have s1 : ∀ {F : Type} [Field F] (φ : e.W →+* F), φ ((t - 1) * c⁻¹.1) = (φ t - 1) / (φ t + 1) := fun φ => by simp [hc, div_eq_mul_inv]
  have s2 : e.w836620 ((t - 1) * c⁻¹.1) = (η : ℤ) * ((t - 1) * c⁻¹.1) := w316243 e ((s1 ((w665339 e).comp e.w836620)).trans (by
    have u0 := (t.isUnit.map (w665339 e)).ne_zero
    have u1 : w665339 e t + 1 ≠ 0 := by simpa [hc] using (c.isUnit.map (w665339 e)).ne_zero
    have w780697 : 1 + w665339 e t ≠ 0 := add_comm _ (1 : ℂ) ▸ u1
    rw [map_mul, s1, RingHom.comp_apply, a]
    rcases Int.units_eq_one_or η with rfl | rfl <;> simp
    field_simp; ring))
  have w624511 := s1 (residue e.W)
  generalize (t - 1) * c⁻¹.1 = s₀ at *
  have w133629 : ((η : ℤ) : e.W) ^ 2 = 1 := by rcases Int.units_eq_one_or η with rfl | rfl <;> simp
  refine ⟨s₀ ^ 2, by rw [map_pow, s2, mul_pow, w133629, one_mul], fun d' s f g h => ?_⟩
  obtain ⟨z, rfl, o⟩ := (k.2 p e l).2.1 s₀ d' s ((residue_ne_zero_iff_isUnit _).1 (w624511 ▸ div_ne_zero t1 t2)) ((w045275 w e).1 g) h
  obtain ⟨ε, o⟩ : ∃ ε : ℤˣ, residue e.W z = residue e.W ((ε : ℤ) * s₀) := o.elim (fun o => ⟨1, (w045275 w e).2 (by simpa using o)⟩)
    fun o => ⟨-1, (w045275 w e).2 (by simpa using o)⟩
  have w538570 := w814979 w e o
  rw [map_mul e.w836620, s2, map_intCast, mul_left_comm, map_mul, ← o, map_intCast] at w538570
  rw [map_mul, w624511, map_intCast] at o
  have n : residue e.W z ≠ 0 ∧ 1 + residue e.W z ≠ 0 ∧ 1 - residue e.W z ≠ 0 ∧
      (1 + residue e.W z) / (1 - residue e.W z) = residue e.W t ^ (ε : ℤ) := by
    have w087246 : 1 + (residue e.W t - 1) / (residue e.W t + 1) = 2 * residue e.W t / (residue e.W t + 1) := by field_simp; ring
    have w105579 : 1 - (residue e.W t - 1) / (residue e.W t + 1) = 2 / (residue e.W t + 1) := by field_simp; ring
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [o, w087246, w105579, ← sub_eq_add_neg, two, t0, t1, t2] <;> field_simp
  obtain ⟨z, rfl⟩ := (residue_ne_zero_iff_isUnit z).1 n.1
  obtain ⟨x, hx⟩ := (residue_ne_zero_iff_isUnit (1 + z.1)).1 (by simpa using n.2.1)
  obtain ⟨y, hy⟩ := (residue_ne_zero_iff_isUnit (1 - z.1)).1 (by simpa using n.2.2.1)
  have w886459 : ∀ {F : Type} [Field F] (φ : e.W →+* F), φ (x * y⁻¹).1 = (1 + φ z) / (1 - φ z) := fun φ => by simp [hx, hy, div_eq_mul_inv]
  have w407511 : e.w836620 z = (η : ℤ) * z := (sq_eq_sq_iff_eq_or_eq_neg.1 (by
    rw [mul_pow, w133629, one_mul, ← map_pow, w316243 e ((map_pow _ _ _).trans h), f])).resolve_right fun q => by
      rw [q, map_neg, map_mul, map_intCast, neg_eq_iff_add_eq_zero, ← two_mul] at w538570
      rcases Int.units_eq_one_or η with rfl | rfl <;> simp [two, n.1] at w538570
  refine ⟨z, x * y⁻¹, ε, rfl, w886459 _, (w886459 _).trans n.2.2.2, w316243 e ((w886459 ((w665339 e).comp e.w836620)).trans ?_)⟩
  rw [RingHom.comp_apply, w407511]
  rcases Int.units_eq_one_or η with rfl | rfl
  · simpa using (w886459 (w665339 e)).symm
  · simp [hx, hy, div_eq_mul_inv, sub_eq_add_neg]

end w581521.w556393.w786757
