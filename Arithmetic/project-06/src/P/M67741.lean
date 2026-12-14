module
public import P.M61427
public import P.M69482
public import P.M91246
public import P.M03178
public import P.M47446
public import P.M77491

@[expose] public section

open w387988 UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace w461327.C

theorem v768555 {K : Type} [Field K] (ι : K →+* ℂ) :
    ∃ f : AlgebraicClosure K →+* ℂ, f.comp (algebraMap K _) = ι := by
  let := ι.toAlgebra
  exact ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).toRingHom,
    RingHom.ext (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).commutes⟩

theorem ext : Ext := fun K _ _ ι => ⟨w081133 ι, fun z h => by
  obtain ⟨f, rfl⟩ := v768555 ι
  obtain ⟨y, rfl⟩ := w516882.v651840.w310009 f z {z} (Set.finite_singleton z)
    fun σ s => h σ fun x => s _
  obtain ⟨x, rfl⟩ := w840223 (x := y) fun g => by
    obtain ⟨σ, s⟩ := w516882.v651840.w564603 f g
    exact f.injective ((s y).symm.trans (h σ fun x => by simp [s]))
  exact ⟨x, rfl⟩⟩

theorem w346118 {L : PeriodPair} {z w : ℂ} (h : z - w ∈ L.lattice) : L.weierstrassP z = L.weierstrassP w := by
  simpa using L.weierstrassP_add_coe w ⟨_, h⟩

theorem w639058 (σ : ℂ →+* ℂ) {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : w266749 W L)
    (hM : w266749 (W.map σ) M) {t u : ℂ}
    (h : w778996 (W.map σ) M u = w535413 σ (w778996 W L t)) :
    (t ∈ L.lattice ↔ u ∈ M.lattice) ∧ (t ∉ L.lattice → M.weierstrassP u = σ (L.weierstrassP t)) := by
  have hF := w532041
  have k : t ∈ L.lattice ↔ u ∈ M.lattice := by
    rw [← w827381 hF hL, ← w827381 hF hM, h]
    exact (map_eq_zero_iff (w565881 σ rfl) (w616696 σ rfl)).symm
  refine ⟨k, fun ht => ?_⟩
  obtain ⟨h₁, e₁⟩ := w251174 hF hL ht
  obtain ⟨h₂, e₂⟩ := w251174 hF hM (k.not.1 ht)
  rw [e₁, e₂] at h
  simp only [w535413] at h
  injection h with hx
  simp only [w204964, map_sub, map_div₀, WeierstrassCurve.map_b₂, map_ofNat] at hx
  linear_combination hx

theorem w502884 (σ : ℂ →+* ℂ) {L₁ L₂ M₁ M₂ : PeriodPair} (a₂ : M₁.g₂ = σ L₁.g₂) (a₃ : M₁.g₃ = σ L₁.g₃)
    (b₂ : M₂.g₂ = σ L₂.g₂) (b₃ : M₂.g₃ = σ L₂.g₃) {β : ℂ} (w564077 : β ≠ 0)
    (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) : (∀ ω ∈ M₁.lattice, σ β * ω ∈ M₂.lattice) ∧
    ∀ z ∉ L₁.lattice, ∀ u ∉ M₁.lattice, M₁.weierstrassP u = σ (L₁.weierstrassP z) →
      (β * z ∈ L₂.lattice ↔ σ β * u ∈ M₂.lattice) ∧
      (β * z ∉ L₂.lattice → M₂.weierstrassP (σ β * u) = σ (L₂.weierstrassP (β * z))) := by
  have hF := w532041
  let W : WeierstrassCurve ℂ := ⟨0, 0, 0, -L₁.g₂ / 4, -L₁.g₃ / 4⟩
  have hL : w266749 W L₁ := by
    constructor <;> simp [W, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆] <;> ring
  have hM : w266749 (W.map σ) M₁ :=
    ⟨by rw [a₂, hL.1, W.map_c₄, map_div₀, map_ofNat], by rw [a₃, hL.2, W.map_c₆, map_div₀, map_ofNat]⟩
  obtain ⟨L', hL', c₂, c₃, -⟩ := w577245 L₂ w564077
  obtain ⟨s, hs⟩ := w444162 (L := L₁) (L' := L') fun ω hω => (hL' ω).2 (hβ ω hω)
  obtain ⟨M', s', hs', e, he⟩ := w792205 hF σ hL hM hs
  have w118748 := (map_ne_zero σ).2 w564077
  obtain ⟨M₃, w188905, d₂, d₃, -⟩ := w577245 M₂ w118748
  have hM' : ∀ z, z ∈ M'.lattice ↔ σ β * z ∈ M₂.lattice := fun z => by
    rw [← w188905, w006740 (L := M') (L' := M₃)]
    · rw [d₂, b₂, ← map_pow, ← map_mul, ← c₂, w110336 hs', w110336 hs,
        ← Finset.sum_coe_sort s', ← Finset.sum_coe_sort s, ← e.sum_comp]
      simp only [fun t => (he t).1, map_add, map_sum, map_sub, map_mul, map_pow, map_ofNat, a₂]
    · rw [d₃, b₃, ← map_pow, ← map_mul, ← c₃, w143140 hs', w143140 hs,
        ← Finset.sum_coe_sort s', ← Finset.sum_coe_sort s, ← e.sum_comp]
      simp only [fun t => (he t).1, map_add, map_sum, map_sub, map_mul, map_pow, map_ofNat, a₂, a₃]
  have m : ∀ ω ∈ M₁.lattice, σ β * ω ∈ M₂.lattice := fun ω h => (hM' ω).1 (hs'.1 h)
  refine ⟨m, fun z hz u hu h => ?_⟩
  obtain ⟨z', hz'⟩ := w803032 hF hM (w535413 σ (w778996 W L₁ z))
  have P0 := w639058 σ hL hM hz'
  have w300491 := fun t : s => w639058 σ hL hM (t := z - t) (u := z' - e t) (by
    refine (map_sub (w691310 hF hM) _ _).trans ?_
    refine Eq.trans ?_ (congrArg _ (map_sub (w691310 hF hL) _ _)).symm
    refine Eq.trans ?_ (map_sub (w639928 σ) _ _).symm
    exact congrArg₂ _ hz' (he t).2)
  have ker : β * z ∈ L₂.lattice ↔ σ β * z' ∈ M₂.lattice := by
    rw [← hL', ← hM']
    constructor
    · intro k
      obtain ⟨t, ht, k⟩ := (hs.2.2.2 z k).resolve_left hz
      simpa using add_mem (hs'.1 ((w300491 ⟨t, ht⟩).1.1 k)) (hs'.2.1 _ (e ⟨t, ht⟩).2).1
    · intro k
      obtain ⟨t', ht, k⟩ := (hs'.2.2.2 z' k).resolve_left (P0.1.not.1 hz)
      obtain ⟨t, r⟩ := e.surjective ⟨t', ht⟩
      simpa using add_mem (hs.1 ((w300491 t).1.2 (by rwa [r]))) (hs.2.1 _ t.2).1
  have val : β * z ∉ L₂.lattice → M₂.weierstrassP (σ β * z') = σ (L₂.weierstrassP (β * z)) := fun k => by
    have Q := fun t : s => (w300491 t).2 fun h => k ((hL' z).1 (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1))
    rw [(w234534 w118748 hM' hs' z').1, (w234534 w564077 hL' hs z).1,
      ← Finset.sum_coe_sort s', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, P0.2 hz, Q, fun t => (he t).1]
  rcases (hF M₁).2 u hu z' (P0.1.not.1 hz) (h.trans (P0.2 hz).symm) with k | k <;> have k := m _ k
  · rw [mul_sub] at k
    exact ⟨ker.trans ⟨fun a => by simpa using add_mem k a, fun a => by simpa using sub_mem a k⟩,
      fun a => (w346118 k).trans (val a)⟩
  · rw [mul_add] at k
    exact ⟨ker.trans ⟨fun a => by simpa using sub_mem k a, fun a => by simpa using sub_mem k a⟩,
      fun a => (w346118 (w := -(σ β * z')) (by simpa using k)).trans ((M₂.weierstrassP_neg _).trans (val a))⟩

def v749107 (τ : ℍ) (w : Fin 2 → ℤ) : ℂ := w 0 - w 1 * τ
def v460876 (β : ℂ) (X : w935529) (τ τ' : ℍ) : Prop := ∀ w, β * v749107 τ w = v749107 τ' (X *ᵥ w)

variable {τ τ' : ℍ} {X : w935529} {β : ℂ}

theorem v674953 {z : ℂ} : z ∈ (w177084 τ).lattice ↔ ∃ w, v749107 τ w = z :=
  PeriodPair.mem_lattice.trans ⟨fun ⟨m, n, e⟩ => ⟨![m, -n], by simpa [v749107, w177084] using e⟩,
    fun ⟨w, e⟩ => ⟨w 0, -w 1, by simpa [v749107, w177084, sub_eq_add_neg] using e⟩⟩

theorem w919231 {w w' : Fin 2 → ℤ} (h : v749107 τ w = v749107 τ w') : w = w' := by
  have a : w 1 = w' 1 := by simpa [v749107, τ.im_ne_zero] using congrArg Complex.im h
  have b : w 0 = w' 0 := by simpa [v749107, a] using h
  exact funext (Fin.forall_fin_two.2 ⟨b, a⟩)

theorem v460876.v509008 (h : v460876 β X τ τ') : ∀ ω ∈ (w177084 τ).lattice, β * ω ∈ (w177084 τ').lattice := fun ω k => by
  obtain ⟨w, rfl⟩ := v674953.1 k
  exact v674953.2 ⟨_, (h w).symm⟩

theorem w269820 (h : w891620 X τ τ') : ∃ β ≠ 0, v460876 β X τ τ' := by
  refine ⟨v749107 τ' ![X 0 0, X 1 0], fun z => ?_, fun w => ?_⟩
  · have := w919231 (w' := 0) (z.trans (by simp [v749107]))
    have a : X 0 0 = 0 := congrFun this 0
    have b : X 1 0 = 0 := congrFun this 1
    simpa [det_fin_two, a, b] using h.1
  · simp [v749107, mulVec, dotProduct]
    linear_combination (-w 1 : ℂ) * h.2

theorem w156962 (w564077 : β ≠ 0) (h : ∀ ω ∈ (w177084 τ).lattice, β * ω ∈ (w177084 τ').lattice) :
    ∃ X, w891620 X τ τ' ∧ v460876 β X τ τ' := by
  obtain ⟨a, w986238⟩ := v674953.1 (h _ (v674953.2 ⟨![1, 0], rfl⟩))
  obtain ⟨b, w779527⟩ := v674953.1 (h _ (v674953.2 ⟨![0, 1], rfl⟩))
  simp [v749107] at w986238 w779527
  refine ⟨!![a 0, b 0; a 1, b 1], ⟨?_, ?_⟩, fun w => ?_⟩
  · have a1 := congrArg Complex.re w986238
    have a2 := congrArg Complex.im w986238
    have w747348 := congrArg Complex.re w779527
    have w583709 := congrArg Complex.im w779527
    simp at a1 a2 w747348 w583709
    have k : ((a 0 : ℝ) * b 1 - b 0 * a 1) * τ'.im = Complex.normSq β * τ.im := by
      rw [Complex.normSq_apply]
      linear_combination (b 1 * τ'.im) * a1 - β.re * w583709 - (a 1 * τ'.im) * w747348 + (β.re * τ.re - β.im * τ.im) * -a2
    have := (mul_pos_iff_of_pos_right τ'.im_pos).1 (k ▸ mul_pos (Complex.normSq_pos.2 w564077) τ.im_pos)
    simpa [det_fin_two] using (by exact_mod_cast this : (0 : ℤ) < a 0 * b 1 - b 0 * a 1)
  · simp
    linear_combination (τ : ℂ) * w986238 + w779527
  · simp [v749107, mulVec, dotProduct]
    linear_combination (-w 0 : ℂ) * w986238 - w 1 * w779527

variable {N : ℕ} [NeZero N]

theorem v863220 {w : Fin 2 → ℤ} : v749107 τ w / N ∈ (w177084 τ).lattice ↔ ∀ i, (w i : ZMod N) = 0 := by
  have : (N : ℂ) ≠ 0 := NeZero.ne _
  simp only [v674953, eq_div_iff this, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun ⟨v, e⟩ i => ⟨v i, ?_⟩, fun h => ?_⟩
  · rw [← w919231 (τ := τ) (w := (N : ℤ) • v) (w' := w) (by rw [← e]; simp [v749107]; ring)]; simp
  · choose v w573381 using h
    exact ⟨v, by simp [v749107, w573381]; ring⟩

omit [NeZero N] in
theorem w528696 (a : Fin 2 → ZMod N) : w030968 N a τ = v749107 τ (fun i => (a i).val) / N := by
  simp only [w030968, v749107, Int.cast_natCast]

theorem w318431 {a : Fin 2 → ZMod N} : w030968 N a τ ∈ (w177084 τ).lattice ↔ a = 0 := by
  simp [w528696, v863220, funext_iff]

theorem v460876.w504903 (h : v460876 β X τ τ') (a : Fin 2 → ZMod N) :
    (β * w030968 N a τ ∈ (w177084 τ').lattice ↔ v040221 N X *ᵥ a = 0) ∧
      (w177084 τ').weierstrassP (β * w030968 N a τ) = w102959 N (v040221 N X *ᵥ a) τ' := by
  have k : β * w030968 N a τ - w030968 N (v040221 N X *ᵥ a) τ' ∈ (w177084 τ').lattice := by
    have s : ∀ v w, v749107 τ' v - v749107 τ' w = v749107 τ' (v - w) := fun v w => by simp [v749107]; ring
    rw [w528696, w528696, ← mul_div_assoc, h, ← sub_div, s, v863220]
    simp [mulVec, dotProduct]
  exact ⟨Iff.trans ⟨fun a => by simpa using sub_mem a k, fun a => by simpa using add_mem k a⟩ w318431, w346118 k⟩

end w461327.C
