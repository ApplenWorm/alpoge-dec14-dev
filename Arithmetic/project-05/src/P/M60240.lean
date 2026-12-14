import Mathlib.Data.Rat.Star
import P.M17047
import P.M22665

section
open w403962.w393261
namespace w403962.w732699.v935882

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω Ω' H N : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
  {G : AddSubgroup ((Fin g → ℂ) × w340506 (Fin g))} {ϑ : (Fin g → ℂ) → v892385 (Fin g) 4 → ℂ}

noncomputable def w730111 (H : Matrix (Fin g) (Fin g) ℂ) :
    LinearMap.BilinForm ℝ (Fin g → ℂ) :=
  LinearMap.mk₂ ℝ (fun a b => (w202013 H a b).im) (fun _ _ _ => by
    simp [w202013, mulVec_add])
    (fun _ _ _ => by simp [w202013, mulVec_smul]) (fun _ _ _ => by
      simp [w202013]) fun _ _ _ => by simp [w202013]

theorem w922815 (h : w195558 Ω σ Λ (w872015 g) G)
    (t : w057801 Λ H ϑ)
    (k : ∀ z a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (w456002 4 Ω a b)) = c • ϑ z) :
    H.PosDef ∧ ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, w730111 H l l' = n := by
  obtain ⟨c₀, h₀⟩ := k 0 0 (zero_mem _)
  have x0 : c₀ • ϑ 0 ≠ 0 := fun e => (w153325 h.sg).ne 0 (funext fun b => by
    simpa using congrFun (h₀.trans e) b)
  obtain ⟨a1, a2, a3⟩ := t.v060145 h.w502884 fun e => x0 (by simp [e])
  refine ⟨a1.posDef_iff_isUnit.2 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero H.mulVecLin).2 fun v w573381 => ?_)), a2⟩
  obtain ⟨L, l1, w079641⟩ := w987837 h.sg
  have m : ∀ r : ℝ, r • v ∈ Λ := fun r => by
    obtain ⟨a, ha⟩ := h.left (r • v)
    obtain ⟨c, hc⟩ := k _ _ ha
    rw [← zero_add (r • v), a3 _ (by rw [mulVec_smul, show H *ᵥ v = 0 from w573381, smul_zero]),
      ← inv_smul_smul₀ (left_ne_zero_of_smul x0) (ϑ 0), ← h₀, smul_smul] at hc
    have e : w456002 4 Ω a = σ.symm (c * c₀⁻¹) • w456002 4 Ω 0 :=
      funext fun b => σ.injective (by
      simpa using congrFun hc b)
    rw [h.sg.w332979,
      h.sg.w332979, smul_smul,
      ← eq_inv_smul_iff₀ (w232323 _), smul_smul] at e
    have := (w079641.inj _ _).1 ⟨_, e⟩
    rw [show w635763 Ω 0 = 0 by
      ext; simp [w635763, w903786, mulVec, dotProduct], sub_zero, l1, ← h.snd] at this
    simpa [h.fst] using sub_mem ha this
  have := h.w502884.1
  simpa using PreconnectedSpace.constant (f := fun r : ℝ => (⟨r • v, m r⟩ : Λ)) inferInstance
    (by fun_prop) (x := 1) (y := 0)

theorem w968668 {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : n ≠ 0)
    (x : E) :
    n • (n : ℝ)⁻¹ • x = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]

theorem w955493 (h : w195558 Ω σ Λ (w872015 g) G) {n : ℕ}
    (hn : n ≠ 0) {U : w340506 (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, n • a ∈ w872015 g → (U a, a) ∈ G) : (∀ l ∈ w872015 g, U l ∈ Λ) ∧
      ∀ x ∈ Λ, ∃ l ∈ w872015 g, ∃ y ∈ Λ, x = U l + n • y := by
  refine ⟨fun l hl => by simpa [h.fst] using sub_mem (k l (nsmul_mem hl n)) ((h.snd l).2 hl),
    fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := h.left ((n : ℝ)⁻¹ • x)
  have b : n • a ∈ w872015 g := by
    simpa [w968668 hn, h.snd] using sub_mem (nsmul_mem ha n) ((h.fst x).2 hx)
  refine ⟨_, b, _, by simpa [h.fst] using sub_mem ha (k a b), ?_⟩
  rw [smul_sub, w968668 hn, map_nsmul, add_sub_cancel]

theorem w104007 {l l' : w340506 (Fin g)} (h : l ∈ w872015 g)
    (h' : l' ∈ w872015 g) : ∃ k : ℤ, w040172 l l' = k := by
  obtain ⟨l, rfl⟩ := w923938.1 h
  obtain ⟨l', rfl⟩ := w923938.1 h'
  exact ⟨_, w699023 _ _⟩

theorem w781176 {t : ℝ} : w244397 (2 * t) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [w244397, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun e => ?_, fun e => by rw [e]; push_cast; ring⟩
  exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
    (show _ * (t : ℂ) = _ * (k : ℂ) by linear_combination e)

theorem w633771 {p : ℕ} (hp : p ≠ 0) {U : w340506 (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, (16 * p) • a ∈ w872015 g → ∀ b, (16 * p) • b ∈ w872015 g →
      σ (w244397 (16 * w040172 a b)) = w244397 (w730111 H (U a) (U b))) {l l'}
        (h : l ∈ w872015 g) (h' : l' ∈ w872015 g) :
    (∃ k : ℤ, w040172 l l' = p * k) ↔ ∃ k : ℤ,
      w730111 H (U l) (U l') = 16 * (p * k) := by
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have p1 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have := k (((2 * p : ℕ) : ℝ)⁻¹ • l) (by
    rw [show 16 * p = 8 * (2 * p) by ring, mul_smul, w968668 (by omega)]
    exact nsmul_mem h _) (((4 : ℕ) : ℝ)⁻¹ • l') (by
    rw [show 16 * p = 4 * p * 4 by ring, mul_smul, w968668 (by omega)]
    exact nsmul_mem h' _)
  simp only [map_smul, LinearMap.smul_apply, w478646, w844390,
    smul_eq_mul] at this
  replace this :
    σ (w244397 (2 * (w040172 l l' / p : ℝ))) = w244397
    (2 * (w730111 H (U l) (U l') / (16 * p) : ℝ)) := by
    convert this using 2
    · congr 1
      push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  have e := w781176.symm.trans
    (((EmbeddingLike.map_eq_one_iff (f := σ)).symm.trans
    (by rw [this])).trans w781176)
  simp only [div_eq_iff p0, div_eq_iff (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) p0)] at e
  simpa only [mul_comm, mul_left_comm, mul_assoc] using e

theorem w102097 {p : ℕ} {l : w340506 (Fin g)} (h : l ∈ w872015 g)
    (k : ∀ l' ∈ w872015 g, ∃ k : ℤ, w040172 l l' = p * k) :
      ∃ l' ∈ w872015 g, l = p • l' := by
  obtain ⟨x, rfl⟩ := w923938.1 h
  choose a ha using fun i => k _ (w923938.2 ⟨(0, Pi.single i 1), rfl⟩)
  choose b hb using fun i => k _ (w923938.2 ⟨(-Pi.single i 1, 0), rfl⟩)
  simp only [w699023] at ha hb
  refine ⟨_, w923938.2 ⟨(a, b), rfl⟩, Prod.ext (funext fun i => ?_) (funext fun i =>
    ?_)⟩
  · simpa [w099752] using ha i
  · simpa [w099752] using hb i

theorem w221570 (s : w021954 Ω) (h : H.IsHermitian)
    (k : ∀ a b, w730111 H (N *ᵥ w635763 Ω a) (N *ᵥ w635763 Ω b) = 16 * w040172
      a b) {f : (Fin g → ℂ) → ℂ}
    (d : Differentiable ℂ f) : w547856 Ω 1 fun a => Complex.exp (-(Real.pi / 2) *
      w202013 H (N *ᵥ w635763 Ω ((4⁻¹ : ℝ) • a)) (N *ᵥ w635763 Ω ((4⁻¹ : ℝ) • a))) *
        f (N *ᵥ w635763 Ω ((4⁻¹ : ℝ) • a)) := by
  have e : ∀ z y, w202013 (Nᴴ * H * N) z y = w202013 H (N *ᵥ z) (N *ᵥ y) :=
    fun z y => by
    simp only [w202013, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  obtain ⟨q, w087246, w105579⟩ :=
    w867848 s (isHermitian_conjTranspose_mul_mul N h) fun a b =>
    e _ _ ▸ k a b
  obtain ⟨P, hP⟩ := s.w643088
  have n : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z :=
    N.mulVecLin.toContinuousLinearMap.differentiable
  refine ⟨fun z => Complex.exp (-(Real.pi / 2) * q ((4⁻¹ : ℝ) • z)) * f (N *ᵥ (4⁻¹ : ℝ) • z),
    by fun_prop, fun a => ?_⟩
  have e1 : w635763 Ω ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℝ) • w635763 Ω a := hP ▸ map_smul P _ _
  have e2 : w903786 ((4⁻¹ : ℝ) • a).1 = (4⁻¹ : ℝ) • w903786 a.1 := by
    ext; simp [w903786]
  simp only [← e1, w105579, e, w244397, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [e2, e1, smul_dotProduct, dotProduct_smul]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem w710930 (h : H.IsHermitian) {z l : Fin g → ℂ} :
    Complex.exp (-(Real.pi / 2) * w202013 H (z + l) (z + l)) *
      Complex.exp (Real.pi * (w202013 H z l + w202013 H l l / 2)) =
    w244397 (w730111 H z l) * Complex.exp (-(Real.pi / 2) * w202013 H z z) := by
  rw [w244397, ← Complex.exp_add, ← Complex.exp_add, w554450, w525152 h z l]
  congr 1
  have := Complex.sub_conj (w202013 H z l)
  push_cast at this
  change _ = _ * ((w202013 H z l).im : ℂ) + _
  linear_combination (Real.pi / 2 : ℂ) * this

def w826253 (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (F : w340506 (Fin g) → ℂ) (n : ℕ)
    (U : w340506 (Fin g) →ₗ[ℝ] w340506 (Fin g)) : Prop :=
  (∀ l ∈ w872015 g, U l ∈ w872015 g) ∧ (∀ x ∈ w872015 g, ∃ l ∈ w872015 g,
    ∃ y ∈ w872015 g, x = U l + (4 * n) • y) ∧
    ∀ a, n • a ∈ w872015 g → σ (w498431 Ω a) = F (U a) ∧
      ∀ b, n • b ∈ w872015 g →
        σ (w244397 (w040172 a b)) = w244397 (w040172 (U a) (U b))

theorem w278702 (s : w021954 Ω) (σ : RingAut ℂ) :
    ∃ (Ω' : _) (F : w340506 (Fin g) → ℂ)
    (Γ : AddSubgroup (w340506 (Fin g) × w340506 (Fin g))), w021954 Ω' ∧
      w547856 Ω' 1 F ∧
    (∀ l ∈ w872015 g, ∀ x, F (x + 4 • l) = w244397 (4 * w040172 x l) * F x) ∧
      (∀ x, (x, 0) ∈ Γ → x ∈ w872015 g) ∧
    ∀ n, n ≠ 0 → ∃ (U : _) (d : ℂ), w826253 Ω σ (d • F) n U ∧ ∀ a, n • a ∈ w872015 g →
      (U a, a) ∈ Γ := by
  obtain ⟨Λ, G, h⟩ := w597733 s σ
  obtain ⟨H, ϑ, t, w087246, w105579, w358612⟩ := h.w525098
  obtain ⟨pd, it⟩ := w922815 h t w105579
  have sc : ∀ z y, (w202013 ((16⁻¹ : ℝ) • H) z y).im = 16⁻¹ * w730111 H z y :=
    fun z y => by
    simp [w202013, w730111, smul_mulVec]
  obtain ⟨Ω', N, m, x, s', n0, -, w747348, w583709, w462446, w810668⟩ := w948959 h.w502884
    (pd.smul (show (0 : ℝ) < 16⁻¹ by norm_num)) fun l hl l' hl' => by
      obtain ⟨U, d, hU⟩ := w358612 (16 * 1) (by omega)
      obtain ⟨u1, w780697⟩ := w955493 h (by omega) fun a ha => (hU a ha).1
      obtain ⟨a, a1, b, a2, rfl⟩ := w780697 l hl
      obtain ⟨i, hi⟩ := it b a2 l' hl'
      obtain ⟨a', a3, b', w560602, e⟩ := w780697 l' hl'
      obtain ⟨j, hj⟩ := it _ (u1 a a1) b' w560602
      obtain ⟨k, hk⟩ :=
        (w633771 one_ne_zero (fun a ha => (hU a ha).2.2) a1 a3).1
        (by simpa using w104007 a1 a3)
      refine ⟨i + j + k, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hi, e, map_add,
        map_nsmul, hj, hk]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨rfl, rfl⟩ := w810668 fun p hp l hl k => by
    obtain ⟨U, d, hU⟩ := w358612 (16 * p) (by have := hp.pos; omega)
    obtain ⟨u1, w780697⟩ := w955493 h (by have := hp.pos; omega) fun a ha =>
      (hU a ha).1
    obtain ⟨a, a1, b, a2, rfl⟩ := w780697 l hl
    obtain ⟨a', a3, rfl⟩ := w102097 (p := p) a1 fun l' hl' => by
      obtain ⟨i, hi⟩ := k _ (u1 l' hl')
      obtain ⟨j, hj⟩ := it b a2 _ (u1 l' hl')
      refine (w633771 hp.ne_zero (fun a ha => (hU a ha).2.2) a1 hl').2 ⟨i - j,
        ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hj,
        nsmul_eq_mul] at hi
      push_cast at hi ⊢
      linarith
    exact ⟨_, add_mem (u1 a' a3) (nsmul_mem a2 16), by rw [map_nsmul, smul_add, mul_comm, mul_smul]⟩
  obtain ⟨P, hP⟩ := s'.w643088
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : w340506 (Fin g) ≃ₗ[ℝ] Fin g → ℂ, ∀ a, N *ᵥ w635763 Ω' a = Ψ a :=
    ⟨P.toLinearEquiv.trans ((N.toLinearEquiv' (N.invertibleOfIsUnitDet n0.isUnit)).restrictScalars
      ℝ), fun a => hP ▸ rfl⟩
  have c1 : ∀ a b,
    w730111 H (N *ᵥ w635763 Ω' a) (N *ᵥ w635763 Ω' b) = 16 * w040172 a b :=
    fun a b => by
    rw [w462446, sc]
    ring
  have ho := w221570 s' t.w735293 c1 (differentiable_pi.1 t.diff 0)
  simp only [hΨ, one_smul] at ho c1 w747348 w583709
  have four : ∀ x : w340506 (Fin g), (4⁻¹ : ℝ) • 4 • x = x := fun x => by
    rw [smul_comm]
    exact w968668 four_ne_zero x
  refine ⟨Ω', _, G.comap (Ψ.toAddEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id _)), s', ho,
    fun l hl x => ?_, fun x hx => w747348 x ((h.fst _).1 hx), fun n hn => ?_⟩
  · rw [smul_add, four, map_add, w087246 _ (w583709 l hl), Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      w710930 t.w735293, c1, w478646, mul_assoc]
    congr 2
    push_cast
    ring
  obtain ⟨U, d, hU⟩ := w358612 (4 * n) (by omega)
  obtain ⟨u1, w780697⟩ := w955493 h (by omega) fun a ha => (hU a ha).1
  have r : ∀ a, n • a ∈ w872015 g → (4 * n) • (4⁻¹ : ℝ) • a ∈ w872015 g := fun a ha => by
    rwa [smul_comm, mul_smul, four]
  refine ⟨Ψ.symm.toLinearMap ∘ₗ U, d, ⟨fun l hl => w747348 _ (by simpa using u1 l hl), fun x hx => ?_,
    fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun a ha => by
      simpa using (hU a (by rw [mul_smul]; exact nsmul_mem ha 4)).1⟩
  · obtain ⟨l, l1, y, w223984, e⟩ := w780697 _ (w583709 x hx)
    exact ⟨l, l1, Ψ.symm y, w747348 _ (by simpa using w223984), Ψ.injective (by
      simpa [-nsmul_eq_mul] using e)⟩
  · have := congrFun (hU _ (r a ha)).2.1 0
    rw [w456002, w360844, show w680086 (0 : v892385 (Fin g) 4) = 0 by
      ext <;> simp [w680086], smul_smul] at this
    simpa [w040172, w922061, mul_assoc] using this
  · have := (hU _ (r a ha)).2.2 _ (r b hb)
    change _ = w244397 (w730111 H _ _) at this
    rw [← Ψ.apply_symm_apply (U _), ← Ψ.apply_symm_apply (U ((4⁻¹ : ℝ) • b)), c1] at this
    simp only [map_smul, w478646, w844390] at this
    convert this using 2
    · congr 1
      push_cast
      ring
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      push_cast
      ring

end w403962.w732699.v935882

end

section
open w403962.w393261 w403962.v227629
namespace w403962.w732699.v935882

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : w982096}
  {e : w456366 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (w340506 (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × w340506 (Fin g))}
variable {Ω' : Matrix (Fin g) (Fin g) ℂ} {F : w340506 (Fin g) → ℂ}

theorem w396524 {a : w340506 (Fin g)} (h : w221534 a) :
    ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ w872015 g :=
  let ⟨m, l, a, b⟩ := h
  ⟨m, a, w923938.2 ⟨l, by rw [← b, Nat.cast_smul_eq_nsmul]⟩⟩

theorem w531572 (s : w021954 Ω) (σ : RingAut ℂ) :
    ∃ (Ω' : _) (F : w340506 (Fin g) → ℂ), w021954 Ω' ∧
    w547856 Ω' 1 F ∧ (∀ l ∈ w872015 g, ∀ x,
      F (x + 4 • l) = w244397 (4 * w040172 x l) * F x) ∧
    (∃ x, w221534 x ∧ F x ≠ 0) ∧ ∀ n, n ≠ 0 → ∃ U, w826253 Ω σ F n U := by
  obtain ⟨Ω', F, Γ, s', h, p, z, k⟩ := w278702 s σ
  obtain ⟨a, a1, a2⟩ :=
    w573691.exists_mem_open
    (isOpen_ne_fun s.w515119.v887515
    (continuous_const (y := 0))) (Function.ne_iff.1 s.w071314)
  obtain ⟨m, m0, hm⟩ := w396524 a1
  have w097175 : ∀ {n : ℕ} (k : ℕ) {a}, n • a ∈ w872015 g → (k * n) • a ∈ w872015 g :=
    fun k a e => by
    rw [mul_smul]
    exact nsmul_mem e k
  obtain ⟨U₀, d₀, ⟨u1, -, w780697⟩, w991243⟩ := k (m * (4 * m)) (by positivity)
  have e0 := (w780697 a (by rw [mul_comm]; exact w097175 _ hm)).1
  have ne : (d₀ • F) (U₀ a) ≠ 0 := e0 ▸ (map_ne_zero σ).2 a2
  refine ⟨Ω', d₀ • F, s', h.smul _, fun l hl x => by
    simp only [Pi.smul_apply, p l hl, smul_eq_mul]; ring,
    ⟨_, (w923938.1 (u1 _ hm)).elim fun l e => ⟨m, l, m0, by
      rw [e, map_nsmul, Nat.cast_smul_eq_nsmul]⟩, ne⟩, fun n n0 => ?_⟩
  obtain ⟨U, d, ⟨v1, v2, v3⟩, w490815⟩ := k (n * (m * (4 * m))) (by positivity)
  obtain ⟨c, rfl⟩ : ∃ c, a = (4 * m) • c := ⟨_, (w968668 (by omega) a).symm⟩
  rw [← mul_smul] at hm
  have l1 := z (U c - U₀ c) (by simpa using sub_mem (w490815 c (w097175 n hm)) (w991243 c hm))
  have e1 := (v3 ((4 * m) • c) (w097175 n (by
    rw [smul_comm]; exact nsmul_mem hm _))).1
  obtain ⟨i, hi⟩ := w104007 (u1 _ hm) l1
  rw [show U ((4 * m) • c) = U₀ ((4 * m) • c) + 4 • m • (U c - U₀ c) by
    rw [map_nsmul, map_nsmul, ← mul_smul, smul_sub, add_sub_cancel], e0, Pi.smul_apply,
    Pi.smul_apply, p _ (nsmul_mem l1 m), w205253 (t := 0) (2 * i) (by
      rw [mul_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, w478646] at hi
      rw [← Nat.cast_smul_eq_nsmul ℝ m, w844390, hi]
      push_cast
      ring), w922061, one_mul] at e1
  obtain rfl : d₀ = d := mul_right_cancel₀ (right_ne_zero_of_mul ne) e1
  have w524794 : ∀ {a}, n • a ∈ w872015 g → (n * (m * (4 * m))) • a ∈ w872015 g := fun e => by
    rw [mul_comm]
    exact w097175 _ e
  refine ⟨U, v1, fun x hx => ?_, fun a ha => ⟨(v3 a (w524794 ha)).1, fun b hb =>
    (v3 a (w524794 ha)).2 b (w524794 hb)⟩⟩
  obtain ⟨l, w747348, y, w583709, e⟩ := v2 x hx
  exact ⟨l, w747348, _, nsmul_mem w583709 (m * (4 * m)), by rw [e, smul_smul, mul_assoc 4 n]⟩

theorem w188259 (s : w021954 Ω) (p : ∀ l ∈ w872015 g,
    ∀ x, F (x + 4 • l) = w244397 (4 * w040172 x l) * F x)
    {n : ℕ} (hn : n ≠ 0) {U} (h : w826253 Ω σ F n U) {b} (hb : b ∈ w872015 g) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ x, n • x ∈ w872015 g → w360844 1 b F x = ε * F x := by
  obtain ⟨u1, w780697, w991243⟩ := h
  obtain ⟨l, a1, l₂, a2, rfl⟩ := w780697 b hb
  obtain ⟨k, rfl⟩ := w923938.1 a1
  refine ⟨(-1) ^ (k.1 ⬝ᵥ k.2), by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp,
    fun x hx => ?_⟩
  obtain ⟨a, a3, l₁, w560602, e⟩ := w780697 _ hx
  obtain ⟨a, rfl⟩ : ∃ c, a = n • c := ⟨_, (w968668 hn a).symm⟩
  obtain rfl : x = U a + 4 • l₁ := nsmul_right_injective hn (by
    simp only [e, smul_add, map_nsmul, smul_smul, mul_comm])
  have c1 := congrArg σ (congrFun (s.w065110 k) a)
  rw [w360844, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, Complex.ofReal_one, one_mul,
    (w991243 a a3).1,
    (w991243 _ (nsmul_mem a1 n)).2 a a3, (w991243 _ (by
      rw [smul_add]; exact add_mem a3 (nsmul_mem a1 n))).1, map_add, map_zpow₀, map_neg,
    map_one] at c1
  have m := u1 _ a1
  have w066881 := nsmul_mem a2 n
  rw [mul_smul]
  generalize U (w099752 k) = β, U a = y, n • l₂ = l₃ at c1 m w066881 ⊢
  obtain ⟨i, hi⟩ := w104007 m w560602
  obtain ⟨j, hj⟩ := w104007 m w066881
  obtain ⟨o, ho⟩ := w104007 w066881 w560602
  rw [w360844, add_add_add_comm, ← smul_add, p _ (add_mem w560602 w066881), p _ w560602,
    mul_left_comm ((-1) ^ _), ← c1,
    ← mul_assoc, ← mul_assoc, ← w928827, ← w928827]
  congr 1
  refine w205253 (4 * i + 2 * j + 8 * o) ?_
  simp only [← Nat.cast_smul_eq_nsmul ℝ, w626434, w685715,
    w478646,
    w844390, hi, hj, ho, w925503 (a := l₃) (b := y)]
  push_cast
  ring

theorem w125615 (h : w021954 Ω) (σ : RingAut ℂ) :
    ∃ Ω' F, w021954 Ω' ∧ w967834 Ω' (w429632 _) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : w882018 (Fin g) →ₗ[ℚ] w882018 (Fin g), (∀ l ∈ w429632 _,
      U l ∈ w429632 _) ∧ ∀ a, N • a ∈ w429632 _ →
      σ (w498431 Ω (w940000 a)) = F (w940000 (U a)) ∧
        ∀ b, N • b ∈ w429632 _ →
          σ (w244397 (w126535 a b : ℚ)) = w244397 (w126535 (U a) (U b) : ℚ) := by
  obtain ⟨Ω', F, s, h1, p, ⟨x, x1, w838305⟩, k⟩ := w531572 h σ
  refine ⟨Ω', F, s, ⟨h1, fun b hb => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨m, m0, hm⟩ := w396524 x1
    refine ⟨w360844 1 (w940000 b) F x / F x, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := k m m0
      obtain ⟨ε, e1, e2⟩ :=
        w188259 h p m0 hU (w377045.2 hb)
      rwa [e2 x hm, mul_div_cancel_right₀ _ w838305]
    · refine Continuous.ext_on w573691 (h1.w360844 s _).v887515
        (h1.smul _).v887515
        fun y hy => ?_
      obtain ⟨n, n0, hn⟩ := w396524 hy
      obtain ⟨U, hU⟩ := k (m * n) (by positivity)
      obtain ⟨ε, -, e2⟩ := w188259 h p (by
        positivity) hU (w377045.2 hb)
      rw [e2 x (by rw [mul_comm, mul_smul]; exact nsmul_mem hm _), mul_div_cancel_right₀ _ w838305]
      exact e2 y (by rw [mul_smul]; exact nsmul_mem hn _)
  · obtain ⟨U, u1, -, w780697⟩ := k N hN
    obtain ⟨U', v1, v2⟩ := w252033 u1
    have e : ∀ a b : w882018 (Fin g),
      ((w126535 a b : ℚ) : ℂ) = (w040172 (w940000 a) (w940000 b) : ℝ) :=
      fun a b => by
      simp [w040172, w126535, w940000, dotProduct]
    exact ⟨U', v2, fun a ha => ⟨v1 a ▸ (w780697 _ (w273587.2 ha)).1, fun b hb => by
      rw [e, e, v1, v1,
        (w780697 _ (w273587.2 ha)).2 _ (w273587.2 hb)]⟩⟩

theorem w451752 {c E θ} {Φ : w558530 M →* AddMonoid.End
    (w882018 (Fin g) ⧸ w429632 (Fin g))} (h : w246677 e Ω c E θ)
    (hc : c ≠ 0) (k : w767805 E θ Φ)
    (u : ∃ m, ∀ g : w558530 M, w027720 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    w822855 E θ Φ := by
  refine ⟨fun r hr => w282979.v074346 e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.w456816] using w280147 h.sg (r := r) (by
      omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable w456366 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ w456366 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ w456366).trans (by simp))
  obtain ⟨σ, hσ⟩ := w205222 e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, w207706⟩ := w125615 h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q =>
    ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [w360844, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (w207706 N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.w456816, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end w403962.w732699.v935882

end
