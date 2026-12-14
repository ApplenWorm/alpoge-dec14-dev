import P.M26175
import P.M79824
import P.M06556
import P.M41707

namespace w892023.J

open Matrix w217432 w239205 w239205.T w123946 w242173.K Filter Topology w561525
open scoped ComplexOrder
variable {g : ℕ} {Ω Ω' H N : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))} {ϑ : (Fin g → ℂ) → w529675 (Fin g) 4 → ℂ}

noncomputable def w871834 (H : Matrix (Fin g) (Fin g) ℂ) : LinearMap.BilinForm ℝ (Fin g → ℂ) :=
  LinearMap.mk₂ ℝ (fun a b => (v229546 H a b).im) (fun _ _ _ => by simp [v229546, mulVec_add])
    (fun _ _ _ => by simp [v229546, mulVec_smul]) (fun _ _ _ => by simp [v229546]) fun _ _ _ => by simp [v229546]

theorem w290412 (h : w217210 Ω σ Λ (w433119 g) G) (t : w292459 Λ H ϑ)
    (k : ∀ z a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (v821038 4 Ω a b)) = c • ϑ z) :
    H.PosDef ∧ ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, w871834 H l l' = n := by
  obtain ⟨c₀, h₀⟩ := k 0 0 (zero_mem _)
  have x0 : c₀ • ϑ 0 ≠ 0 := fun e => (w993465 h.sg).ne 0 (funext fun b => by
    simpa using congrFun (h₀.trans e) b)
  obtain ⟨a1, a2, a3⟩ := t.v585129 h.w502884 fun e => x0 (by simp [e])
  refine ⟨a1.posDef_iff_isUnit.2 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero H.mulVecLin).2 fun v w573381 => ?_)), a2⟩
  obtain ⟨L, l1, w079641⟩ := w532184 h.sg
  have m : ∀ r : ℝ, r • v ∈ Λ := fun r => by
    obtain ⟨a, ha⟩ := h.left (r • v)
    obtain ⟨c, hc⟩ := k _ _ ha
    rw [← zero_add (r • v), a3 _ (by rw [mulVec_smul, show H *ᵥ v = 0 from w573381, smul_zero]),
      ← inv_smul_smul₀ (left_ne_zero_of_smul x0) (ϑ 0), ← h₀, smul_smul] at hc
    have e : v821038 4 Ω a = σ.symm (c * c₀⁻¹) • v821038 4 Ω 0 := funext fun b => σ.injective (by
      simpa using congrFun hc b)
    rw [h.sg.w176660, h.sg.w176660, smul_smul, ← eq_inv_smul_iff₀ (w714227 _), smul_smul] at e
    have := (w079641.inj _ _).1 ⟨_, e⟩
    rw [show w443008 Ω 0 = 0 by ext; simp [w443008, w040329, mulVec, dotProduct], sub_zero, l1, ← h.snd] at this
    simpa [h.fst] using sub_mem ha this
  have := h.w502884.1
  simpa using PreconnectedSpace.constant (f := fun r : ℝ => (⟨r • v, m r⟩ : Λ)) inferInstance
    (by fun_prop) (x := 1) (y := 0)

theorem w924467 {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : n ≠ 0) (x : E) :
    n • (n : ℝ)⁻¹ • x = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]

theorem w851143 (h : w217210 Ω σ Λ (w433119 g) G) {n : ℕ} (hn : n ≠ 0) {U : V (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, n • a ∈ w433119 g → (U a, a) ∈ G) : (∀ l ∈ w433119 g, U l ∈ Λ) ∧
      ∀ x ∈ Λ, ∃ l ∈ w433119 g, ∃ y ∈ Λ, x = U l + n • y := by
  refine ⟨fun l hl => by simpa [h.fst] using sub_mem (k l (nsmul_mem hl n)) ((h.snd l).2 hl),
    fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := h.left ((n : ℝ)⁻¹ • x)
  have b : n • a ∈ w433119 g := by
    simpa [w924467 hn, h.snd] using sub_mem (nsmul_mem ha n) ((h.fst x).2 hx)
  refine ⟨_, b, _, by simpa [h.fst] using sub_mem ha (k a b), ?_⟩
  rw [smul_sub, w924467 hn, map_nsmul, add_sub_cancel]

theorem w593671 {l l' : V (Fin g)} (h : l ∈ w433119 g) (h' : l' ∈ w433119 g) : ∃ k : ℤ, sym l l' = k := by
  obtain ⟨l, rfl⟩ := w521204.w803498.1 h
  obtain ⟨l', rfl⟩ := w521204.w803498.1 h'
  exact ⟨_, w319795 _ _⟩

theorem w363434 {t : ℝ} : ex (2 * t) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun e => ?_, fun e => by rw [e]; push_cast; ring⟩
  exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
    (show _ * (t : ℂ) = _ * (k : ℂ) by linear_combination e)

theorem w776783 {p : ℕ} (hp : p ≠ 0) {U : V (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, (16 * p) • a ∈ w433119 g → ∀ b, (16 * p) • b ∈ w433119 g →
      σ (ex (16 * sym a b)) = ex (w871834 H (U a) (U b))) {l l'} (h : l ∈ w433119 g) (h' : l' ∈ w433119 g) :
    (∃ k : ℤ, sym l l' = p * k) ↔ ∃ k : ℤ, w871834 H (U l) (U l') = 16 * (p * k) := by
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have p1 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have := k (((2 * p : ℕ) : ℝ)⁻¹ • l) (by
    rw [show 16 * p = 8 * (2 * p) by ring, mul_smul, w924467 (by omega)]
    exact nsmul_mem h _) (((4 : ℕ) : ℝ)⁻¹ • l') (by
    rw [show 16 * p = 4 * p * 4 by ring, mul_smul, w924467 (by omega)]
    exact nsmul_mem h' _)
  simp only [map_smul, LinearMap.smul_apply, w370283, w542873, smul_eq_mul] at this
  replace this : σ (ex (2 * (sym l l' / p : ℝ))) = ex (2 * (w871834 H (U l) (U l') / (16 * p) : ℝ)) := by
    convert this using 2
    · congr 1
      push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  have e := w363434.symm.trans (((EmbeddingLike.map_eq_one_iff (f := σ)).symm.trans
    (by rw [this])).trans w363434)
  simp only [div_eq_iff p0, div_eq_iff (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) p0)] at e
  simpa only [mul_comm, mul_left_comm, mul_assoc] using e

theorem w024165 {p : ℕ} {l : V (Fin g)} (h : l ∈ w433119 g)
    (k : ∀ l' ∈ w433119 g, ∃ k : ℤ, sym l l' = p * k) : ∃ l' ∈ w433119 g, l = p • l' := by
  obtain ⟨x, rfl⟩ := w521204.w803498.1 h
  choose a ha using fun i => k _ (w521204.w803498.2 ⟨(0, Pi.single i 1), rfl⟩)
  choose b hb using fun i => k _ (w521204.w803498.2 ⟨(-Pi.single i 1, 0), rfl⟩)
  simp only [w319795] at ha hb
  refine ⟨_, w521204.w803498.2 ⟨(a, b), rfl⟩, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · simpa [w502884] using ha i
  · simpa [w502884] using hb i

theorem w173620 (s : w421579 Ω) (h : H.IsHermitian)
    (k : ∀ a b, w871834 H (N *ᵥ w443008 Ω a) (N *ᵥ w443008 Ω b) = 16 * sym a b) {f : (Fin g → ℂ) → ℂ}
    (d : Differentiable ℂ f) : w750543 Ω 1 fun a => Complex.exp (-(Real.pi / 2) *
      v229546 H (N *ᵥ w443008 Ω ((4⁻¹ : ℝ) • a)) (N *ᵥ w443008 Ω ((4⁻¹ : ℝ) • a))) *
        f (N *ᵥ w443008 Ω ((4⁻¹ : ℝ) • a)) := by
  have e : ∀ z y, v229546 (Nᴴ * H * N) z y = v229546 H (N *ᵥ z) (N *ᵥ y) := fun z y => by
    simp only [v229546, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  obtain ⟨q, w087246, w105579⟩ := w987175.w499379 s (isHermitian_conjTranspose_mul_mul N h) fun a b => e _ _ ▸ k a b
  obtain ⟨P, hP⟩ := s.w867373
  have n : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z :=
    N.mulVecLin.toContinuousLinearMap.differentiable
  refine ⟨fun z => Complex.exp (-(Real.pi / 2) * q ((4⁻¹ : ℝ) • z)) * f (N *ᵥ (4⁻¹ : ℝ) • z),
    by fun_prop, fun a => ?_⟩
  have e1 : w443008 Ω ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℝ) • w443008 Ω a := hP ▸ map_smul P _ _
  have e2 : w040329 ((4⁻¹ : ℝ) • a).1 = (4⁻¹ : ℝ) • w040329 a.1 := by ext; simp [w040329]
  simp only [← e1, w105579, e, ex, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [e2, e1, smul_dotProduct, dotProduct_smul]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem w712050 (h : H.IsHermitian) {z l : Fin g → ℂ} :
    Complex.exp (-(Real.pi / 2) * v229546 H (z + l) (z + l)) *
      Complex.exp (Real.pi * (v229546 H z l + v229546 H l l / 2)) =
    ex (w871834 H z l) * Complex.exp (-(Real.pi / 2) * v229546 H z z) := by
  rw [ex, ← Complex.exp_add, ← Complex.exp_add, w987175.w534684, w987175.w814679 h z l]
  congr 1
  have := Complex.sub_conj (v229546 H z l)
  push_cast at this
  change _ = _ * ((v229546 H z l).im : ℂ) + _
  linear_combination (Real.pi / 2 : ℂ) * this

def w041006 (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (F : V (Fin g) → ℂ) (n : ℕ)
    (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop :=
  (∀ l ∈ w433119 g, U l ∈ w433119 g) ∧ (∀ x ∈ w433119 g, ∃ l ∈ w433119 g, ∃ y ∈ w433119 g, x = U l + (4 * n) • y) ∧
    ∀ a, n • a ∈ w433119 g → σ (w385834 Ω a) = F (U a) ∧
      ∀ b, n • b ∈ w433119 g → σ (ex (sym a b)) = ex (sym (U a) (U b))

theorem w383184 (s : w421579 Ω) (σ : RingAut ℂ) : ∃ (Ω' : _) (F : V (Fin g) → ℂ)
    (Γ : AddSubgroup (V (Fin g) × V (Fin g))), w421579 Ω' ∧ w750543 Ω' 1 F ∧
    (∀ l ∈ w433119 g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x) ∧ (∀ x, (x, 0) ∈ Γ → x ∈ w433119 g) ∧
    ∀ n, n ≠ 0 → ∃ (U : _) (d : ℂ), w041006 Ω σ (d • F) n U ∧ ∀ a, n • a ∈ w433119 g → (U a, a) ∈ Γ := by
  obtain ⟨Λ, G, h⟩ := w969347 s σ
  obtain ⟨H, ϑ, t, w087246, w105579, w358612⟩ := h.w098123
  obtain ⟨pd, it⟩ := w290412 h t w105579
  have sc : ∀ z y, (v229546 ((16⁻¹ : ℝ) • H) z y).im = 16⁻¹ * w871834 H z y := fun z y => by
    simp [v229546, w871834, smul_mulVec]
  obtain ⟨Ω', N, m, x, s', n0, -, w747348, w583709, w462446, w810668⟩ := w861435 h.w502884
    (pd.smul (show (0 : ℝ) < 16⁻¹ by norm_num)) fun l hl l' hl' => by
      obtain ⟨U, d, hU⟩ := w358612 (16 * 1) (by omega)
      obtain ⟨u1, w780697⟩ := w851143 h (by omega) fun a ha => (hU a ha).1
      obtain ⟨a, a1, b, a2, rfl⟩ := w780697 l hl
      obtain ⟨i, hi⟩ := it b a2 l' hl'
      obtain ⟨a', a3, b', w560602, e⟩ := w780697 l' hl'
      obtain ⟨j, hj⟩ := it _ (u1 a a1) b' w560602
      obtain ⟨k, hk⟩ := (w776783 one_ne_zero (fun a ha => (hU a ha).2.2) a1 a3).1
        (by simpa using w593671 a1 a3)
      refine ⟨i + j + k, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hi, e, map_add,
        map_nsmul, hj, hk]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨rfl, rfl⟩ := w810668 fun p hp l hl k => by
    obtain ⟨U, d, hU⟩ := w358612 (16 * p) (by have := hp.pos; omega)
    obtain ⟨u1, w780697⟩ := w851143 h (by have := hp.pos; omega) fun a ha => (hU a ha).1
    obtain ⟨a, a1, b, a2, rfl⟩ := w780697 l hl
    obtain ⟨a', a3, rfl⟩ := w024165 (p := p) a1 fun l' hl' => by
      obtain ⟨i, hi⟩ := k _ (u1 l' hl')
      obtain ⟨j, hj⟩ := it b a2 _ (u1 l' hl')
      refine (w776783 hp.ne_zero (fun a ha => (hU a ha).2.2) a1 hl').2 ⟨i - j, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hj,
        nsmul_eq_mul] at hi
      push_cast at hi ⊢
      linarith
    exact ⟨_, add_mem (u1 a' a3) (nsmul_mem a2 16), by rw [map_nsmul, smul_add, mul_comm, mul_smul]⟩
  obtain ⟨P, hP⟩ := s'.w867373
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : V (Fin g) ≃ₗ[ℝ] Fin g → ℂ, ∀ a, N *ᵥ w443008 Ω' a = Ψ a :=
    ⟨P.toLinearEquiv.trans ((N.toLinearEquiv' (N.invertibleOfIsUnitDet n0.isUnit)).restrictScalars
      ℝ), fun a => hP ▸ rfl⟩
  have c1 : ∀ a b, w871834 H (N *ᵥ w443008 Ω' a) (N *ᵥ w443008 Ω' b) = 16 * sym a b := fun a b => by
    rw [w462446, sc]
    ring
  have ho := w173620 s' t.w735293 c1 (differentiable_pi.1 t.diff 0)
  simp only [hΨ, one_smul] at ho c1 w747348 w583709
  have four : ∀ x : V (Fin g), (4⁻¹ : ℝ) • 4 • x = x := fun x => by
    rw [smul_comm]
    exact w924467 four_ne_zero x
  refine ⟨Ω', _, G.comap (Ψ.toAddEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id _)), s', ho,
    fun l hl x => ?_, fun x hx => w747348 x ((h.fst _).1 hx), fun n hn => ?_⟩
  · rw [smul_add, four, map_add, w087246 _ (w583709 l hl), Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      w712050 t.w735293, c1, w370283, mul_assoc]
    congr 2
    push_cast
    ring
  obtain ⟨U, d, hU⟩ := w358612 (4 * n) (by omega)
  obtain ⟨u1, w780697⟩ := w851143 h (by omega) fun a ha => (hU a ha).1
  have r : ∀ a, n • a ∈ w433119 g → (4 * n) • (4⁻¹ : ℝ) • a ∈ w433119 g := fun a ha => by
    rwa [smul_comm, mul_smul, four]
  refine ⟨Ψ.symm.toLinearMap ∘ₗ U, d, ⟨fun l hl => w747348 _ (by simpa using u1 l hl), fun x hx => ?_,
    fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun a ha => by
      simpa using (hU a (by rw [mul_smul]; exact nsmul_mem ha 4)).1⟩
  · obtain ⟨l, l1, y, w223984, e⟩ := w780697 _ (w583709 x hx)
    exact ⟨l, l1, Ψ.symm y, w747348 _ (by simpa using w223984), Ψ.injective (by
      simpa [-nsmul_eq_mul] using e)⟩
  · have := congrFun (hU _ (r a ha)).2.1 0
    rw [w242173.K.v821038, v159054, show v749107 (0 : w529675 (Fin g) 4) = 0 by ext <;> simp [v749107], smul_smul] at this
    simpa [sym, w287139, mul_assoc] using this
  · have := (hU _ (r a ha)).2.2 _ (r b hb)
    change _ = ex (w871834 H _ _) at this
    rw [← Ψ.apply_symm_apply (U _), ← Ψ.apply_symm_apply (U ((4⁻¹ : ℝ) • b)), c1] at this
    simp only [map_smul, w370283, w542873] at this
    convert this using 2
    · congr 1
      push_cast
      ring
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      push_cast
      ring

end w892023.J
