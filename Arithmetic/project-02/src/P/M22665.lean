import P.M72640
import P.M98138

namespace w403962.w732699.v106995

open Matrix Complex ComplexConjugate
variable {m n M M' κ κ' : ℕ} {σ : RingAut ℂ}
section
open Filter Topology

theorem w446084 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : AddSubgroup V}
    (hc : IsClosed (S : Set V)) {g : ℕ → V} (hg : ∀ n, g n ∈ S) {r : ℕ → ℝ} (w575353 : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 0)) {w : V} (hw : Tendsto (fun n => (r n)⁻¹ • g n) atTop (𝓝 w))
    (s : ℝ) : s • w ∈ S := by
  have t : Tendsto (fun n => (⌊s / r n⌋ : ℝ) * r n) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => s - r n) (h := fun _ => s)
      (by simpa using hr.const_sub s) tendsto_const_nhds (fun n => ?_) fun n => ?_
    · have := (div_lt_iff₀ (w575353 n)).1 (Int.lt_floor_add_one (s / r n))
      simp only
      linarith
    · exact (le_div_iff₀ (w575353 n)).1 (Int.floor_le _)
  refine hc.mem_of_tendsto (t.smul hw) (Eventually.of_forall fun n => ?_)
  rw [smul_smul, mul_inv_cancel_right₀ (w575353 n).ne', Int.cast_smul_eq_zsmul]
  exact S.zsmul_mem (hg n) _

end

end w403962.w732699.v106995

namespace w403962.w732699

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type} [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (n i)]

def w129427 (i : ι) : w882018 (Σ i, n i) →ₗ[ℚ] w882018 (n i) :=
  (LinearMap.funLeft ℚ ℚ (Sigma.mk i)).prodMap (LinearMap.funLeft ℚ ℚ (Sigma.mk i))

def w486571 (a : ∀ i, w882018 (n i)) : w882018 (Σ i, n i) :=
  (fun x => (a x.1).1 x.2, fun x => (a x.1).2 x.2)

def w378145 {R : Type} (x : (Σ i, n i) → R) (i : ι) : n i → R := fun t => x ⟨i, t⟩

def w580414 {R : Type} (a : ((Σ i, n i) → R) × ((Σ i, n i) → R)) (i : ι) :
    (n i → R) × (n i → R) :=
  (w378145 a.1 i, w378145 a.2 i)

omit [DecidableEq ι] [∀ i, DecidableEq (n i)] in
theorem w994571 {R : Type} [CommRing R] (x y : (Σ i, n i) → R) :
    x ⬝ᵥ y = ∑ i, w378145 x i ⬝ᵥ w378145 y i := Fintype.sum_sigma _

omit [∀ i, DecidableEq (n i)] in
theorem w694762 {R : Type} [CommRing R] (A : ∀ i,
    Matrix (n i) (n i) R) (x : (Σ i, n i) → R) (i) :
    w378145 (blockDiagonal' A *ᵥ x) i = A i *ᵥ w378145 x i := by
  funext t
  change blockDiagonal' A ⟨i, t⟩ ⬝ᵥ x = _
  rw [w994571, Finset.sum_eq_single i (fun i' _ c => ?_) (by simp)]
  · exact congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_eq _ _ _ _)
  · exact (congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_ne _ _ _ c.symm)).trans
      (zero_dotProduct _)

section
variable {Ω : ∀ i, Matrix (n i) (n i) ℂ}

omit [∀ i, DecidableEq (n i)] in
theorem w635570 (a : w340506 (Σ i, n i)) (i) :
    w378145 (w635763 (blockDiagonal' Ω) a) i = w635763 (Ω i) (w580414 a i) :=
  congrArg (· + w903786 (w378145 a.2 i)) (w694762 Ω
    (w903786 a.1) i)

omit [∀ i, DecidableEq (n i)] in
theorem w473067 (h : ∀ i, w021954 (Ω i)) :
    w021954 (blockDiagonal' Ω) := by
  have s : (blockDiagonal' Ω).IsSymm := by
    rw [IsSymm, blockDiagonal'_transpose]
    simp only [fun i => (h i).1.eq]
  refine ⟨s, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (s.map _)) fun x hx => ?_⟩
  obtain ⟨⟨i, t⟩, hi⟩ := Function.ne_iff.1 hx
  rw [blockDiagonal'_map _ _ Complex.zero_im, star_trivial, w994571]
  simp only [w694762]
  exact Finset.sum_pos' (fun i _ => (h i).2.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ _, (h i).2.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨t, hi⟩)⟩

end

theorem w423754 {k κ : Type} [Field k] {m : Type} [Fintype m] [DecidableEq m] {r : ℕ}
    {E : ℚ → k}
    {θ : w882018 m → k} (h : w282979 r E θ) (s : Finset κ) (t : κ → ℚ) :
    E (∑ i ∈ s, t i) = ∏ i ∈ s, E (t i) := by
  have h0 : E 0 = 1 := by
    have := h.add 0 1
    rw [zero_add, h.one] at this
    linear_combination this
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, h.add, ih]

theorem w013093 (a b : w882018 (Σ i, n i)) (x : ∀ i, w882018 (n i)) :
    (∀ i, w129427 i (w486571 x) = x i) ∧
    (w486571 fun i => w129427 i a) = a ∧ w126535 a b = ∑ i,
      w126535 (w129427 i a) (w129427 i b) ∧
      (a ∈ w429632 _ ↔ ∀ i, w129427 i a ∈ w429632 _) := by
  refine ⟨fun _ => rfl, rfl, ?_, ?_⟩
  · simp only [w126535, w994571, ← Finset.sum_sub_distrib]
    rfl
  · simp only [w429632, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ,
      true_imp_iff,
      Sigma.forall, forall_and]
    rfl

theorem w505582 (a b : w882018 (Σ i, n i)) :
    w126535 a b = ∑ i, w126535 (w129427 i a) (w129427 i b) :=
  (w013093 a b 0).2.2.1

theorem w358420 {a : w882018 (Σ i, n i)} :
    a ∈ w429632 _ ↔ ∀ i, w129427 i a ∈ w429632 _ :=
  (w013093 a a 0).2.2.2

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem w637421 {a b : w882018 (Σ i, n i)} (h : ∀ i, w129427 i a = w129427 i b) :
    a = b :=
  congrArg w486571 (funext h)

def w291295 (U : ∀ i, w882018 (n i) →ₗ[ℚ] w882018 (n i)) :
    w882018 (Σ i, n i) →ₗ[ℚ] w882018 (Σ i, n i) where
  toFun a := w486571 fun i => U i (w129427 i a)
  map_add' a b := w637421 fun i => by
    rw [map_add]; exact (U i ∘ₗ w129427 i).map_add a b
  map_smul' c a := w637421 fun i => by
    rw [map_smul]; exact (U i ∘ₗ w129427 i).map_smul c a

noncomputable def w424233 {m : Type} [Fintype m] [DecidableEq m] (Ω : Matrix m m ℂ) :
    w882018 m →+ m → ℂ :=
  AddMonoidHom.mk' (fun a => w635763 Ω (w940000 a)) fun a b => by
    rw [← w489543]
    congr 1
    ext <;> simp [w940000]

end w403962.w732699

section

open w403962.v227629
namespace w403962.w732699

open Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r l : ℕ} {E : ℚ →
    k} {θ : w882018 n → k}
  {L : AddSubgroup (w882018 n)} {R : Finset (w882018 n)}

theorem w711036 (h : w282979 r E θ) : E 0 = 1 := by
  simpa [h.add, h.one] using (h.add 1 0).symm

theorem w975619 (h : w282979 r E θ) (m : ℕ) (t : ℚ) :
    E (m * t) = E t ^ m := by
  induction m with
  | zero => simpa using w711036 h
  | succ m ih => rw [Nat.cast_succ, add_one_mul, h.add, ih, pow_succ]

theorem w667479 (h : w282979 r E θ) (z : ℤ) : E (2 * z) = 1 := by
  have e : ∀ m : ℕ, E (2 * m) = 1 := fun m => by
    have := w975619 h (2 * m) 1
    rw [h.one, pow_mul] at this
    simpa using this
  obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg
  · exact e m
  · have := h.add (2 * (-m : ℤ)) (2 * m)
    rw [e, mul_one] at this
    rw [← this, ← w711036 h]
    congr 1
    push_cast
    ring

theorem w785827 (h : w282979 r E θ) {k' : Type} [Field k'] (g : k →+* k') :
    w282979 r (fun t => g (E t)) fun a => g (θ a) :=
  w282979.v074346 (f := RingHom.id k) (fun _ _ e => e) g one_ne_zero (by simpa using h)

theorem w983712 (m : ℕ) (x : w882018 n) :
    (m • x).1 ⬝ᵥ (m • x).2 = m ^ 2 * (x.1 ⬝ᵥ x.2) := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem w860462 {m : ℕ} (hm : m ≠ 0) (a : w882018 n) : ∃ b, a = m • b :=
    ⟨(m : ℚ)⁻¹ • a, by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hm)]⟩

theorem w149068 (h : w282979 r E θ) {U : w882018 n →ₗ[ℚ] w882018 n}
    {m : ℕ} (hm : m ≠ 0)
    (hU : ∀ a, (2 * m ^ 2) • a ∈ w429632 n → U a - a ∈ w429632 n) {a : w882018 n}
      (ha : m • a ∈ w429632 n) :
    ∃ y ∈ w429632 n, U a = a + y ∧ E (y.1 ⬝ᵥ y.2 + w126535 a y) = 1 := by
  obtain ⟨b, rfl⟩ := w860462 (m := 2 * m) (by positivity) a
  have hμ := hU b (by rwa [smul_smul, show m * (2 * m) = 2 * m ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := w342871 ha hμ
  refine ⟨_, nsmul_mem hμ (2 * m), by rw [smul_sub, add_sub_cancel, map_nsmul], ?_⟩
  generalize (2 * m) • b = a at e1
  rw [← w667479 h (2 * m ^ 2 * t + s), w983712, e2]
  congr 1
  simp only [w735552, map_nsmul, LinearMap.smul_apply] at e1 ⊢
  simp only [nsmul_eq_mul] at e1 ⊢
  push_cast
  linear_combination 2 * e1

end

theorem w024437 {p D : ℕ} [Fact p.Prime] (h : ¬ p ∣ D) :
    ‖(D : PadicAlgCl p)‖ = 1 :=
  le_antisymm (IsUltrametricDist.norm_natCast_le_one _ D) (not_lt.1 fun l =>
    h (v106995.w013709.1 l))

end w403962.w732699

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
section
variable {W : Type} [AddCommGroup W] {β : W →ₗ[ℤ] W →ₗ[ℤ] ℤ}

structure w121684 (β : W →ₗ[ℤ] W →ₗ[ℤ] ℤ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (e f : κ → W) (d : κ → ℕ) : Prop where
  pos : ∀ i, d i ≠ 0
  w221971 : ∀ i j, β (e i) (e j) = 0
  w511031 : ∀ i j, β (f i) (f j) = 0
  w160708 : ∀ i j, β (e i) (f j) = if i = j then (d i : ℤ) else 0
  dec : ∀ w, ∃ (a b : κ → ℤ) (u : W), w = ∑ i, a i • e i + ∑ i, b i • f i + u ∧
    ∀ j, β u (e j) = 0 ∧ β u (f j) = 0

variable {κ : Type} [Fintype κ] [DecidableEq κ] {e f : κ → W} {d : κ → ℕ}

theorem w121684.v230108 (alt : ∀ u v, β u v = -β v u) (nd : ∀ u,
    (∀ v, β u v = 0) → u = 0)
    (G : w121684 β e f d) {w : W} (w579066 : w ≠ 0) (hw : ∀ j, β w (e j) = 0 ∧
      β w (f j) = 0) :
    ∃ (e' f' : Option κ → W) (d' : Option κ → ℕ), w121684 β e' f' d' := by
  classical
  let C : W → Prop := fun u => ∀ j, β u (e j) = 0 ∧ β u (f j) = 0
  have ex : ∃ n : ℕ, n ≠ 0 ∧ ∃ x y, C x ∧ C y ∧ β x y = n := by
    obtain ⟨y, hy⟩ := not_forall.1 (mt (nd w) w579066)
    obtain ⟨a, b, u, rfl, hu⟩ := G.dec y
    replace hy : β w u ≠ 0 := by simpa [hw] using hy
    refine ⟨(β w u).natAbs, by simpa using hy, ?_⟩
    rcases Int.natAbs_eq (β w u) with c | c
    · exact ⟨w, u, hw, hu, c⟩
    · exact ⟨u, w, hu, hw, by rw [alt]; omega⟩
  obtain ⟨n0, x, y, hx, hy, w037897⟩ := Nat.find_spec ex
  have w544947 : ∀ x y, C x → C y → 0 ≤ β x y → β x y < Nat.find ex → β x y = 0 := fun x y a b c l =>
    by_contra fun k => Nat.find_min ex (m := (β x y).toNat) (by omega)
      ⟨by omega, x, y, a, b, by omega⟩
  generalize Nat.find ex = n at *
  have z0 : ∀ u, β u u = 0 := fun u => by have := alt u u; omega
  have w169351 : ∀ {v}, C v → ∀ j, β (e j) v = 0 ∧ β (f j) v = 0 := fun h j => by
    rw [alt (e j), alt (f j)]; simp [h j]
  have w582664 : ∀ {u v} (q : ℤ), C u → C v → C (u - q • v) := fun q a b j => by simp [a j, b j]
  have n1 : (0 : ℤ) < n := by omega
  refine ⟨(·.elim x e), (·.elim y f), (·.elim n d), ?_, ?_, ?_, ?_, fun w => ?_⟩
  · rintro (_ | i)
    exacts [n0, G.pos i]
  · rintro (_ | i) (_ | j) <;> simp [z0, hx _, w169351 hx, G.w221971]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy _, w169351 hy, G.w511031]
  · rintro (_ | i) (_ | j) <;> simp [w037897, hx _, w169351 hy, G.w160708]
  · obtain ⟨a, b, u, rfl, hu⟩ := G.dec w
    have e1 : β (u - (β u y / n) • x) y = β u y % n := by simp [w037897, Int.emod_def, mul_comm]
    have e2 : β x (u - (β x u / n) • y) = β x u % n := by simp [w037897, Int.emod_def, mul_comm]
    have w456038 := w544947 _ _ (w582664 _ hu hx) hy (e1 ▸ Int.emod_nonneg _ n1.ne') (e1 ▸ Int.emod_lt_of_pos _ n1)
    have w475049 := w544947 _ _ hx (w582664 _ hu hy) (e2 ▸ Int.emod_nonneg _ n1.ne') (e2 ▸ Int.emod_lt_of_pos _ n1)
    refine ⟨(·.elim (β u y / n) a), (·.elim (β x u / n) b), u - (β u y / n) • x - (β x u / n) • y,
      by simp only [Fintype.sum_option, Option.elim]; abel, ?_⟩
    rintro (_ | j)
    · constructor
      · rw [alt, neg_eq_zero]; simpa [z0] using w475049
      · simpa [z0] using w456038
    · exact w582664 _ (w582664 _ hu hx) hy j

theorem w121684.v548843 (w815951 : ∀ u v,
    β u v = -β v u) (G : w121684 β e f d) :
    LinearIndependent ℤ (Sum.elim e f) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.w511031, G.w160708, G.pos] using congrArg (fun v => β v (f i)) ha
  · simpa [G.w221971, G.w160708, G.pos] using congrArg (β (e i)) ha

theorem w977457 [Module.Finite ℤ W] [Module.Free ℤ W] (alt : ∀ u v,
    β u v = -β v u)
    (nd : ∀ u, (∀ v, β u v = 0) → u = 0) (hc : Module.finrank ℤ W = 2 * g) :
    ∃ (e f : Fin g → W) (d : Fin g → ℕ), (∀ i, d i ≠ 0) ∧ (∀ i j, β (e i) (e j) = 0) ∧
      (∀ i j, β (f i) (f j) = 0) ∧ (∀ i j, β (e i) (f j) = if i = j then (d i : ℤ) else 0) ∧
      ∀ w, ∃ a b : Fin g → ℤ, w = ∑ i, a i • e i + ∑ i, b i • f i := by
  obtain ⟨κ, _, _, e, f, d, G, full⟩ : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (e f : κ → W) (d : κ → ℕ), w121684 β e f d ∧
        ∀ w, (∀ j, β w (e j) = 0 ∧ β w (f j) = 0) → w = 0 := by
    by_contra! h
    have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (e f : κ → W)
        (d : κ → ℕ), w121684 β e f d ∧ n ≤ Fintype.card κ := fun n => by
      induction n with
      | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, Empty.elim,
          ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
            fun w => ⟨0, 0, w, by simp, fun i => i.elim⟩⟩, Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨κ, _, _, e, f, s, G, hn⟩ := ih
        obtain ⟨w, hw, w579066⟩ := h κ _ _ e f s G
        obtain ⟨e', f', s', G'⟩ := G.v230108 alt nd w579066 hw
        exact ⟨_, inferInstance, inferInstance, e', f', s', G', by simpa using hn⟩
    obtain ⟨κ, _, _, e, f, s, G, hn⟩ := key (Module.finrank ℤ W + 1)
    have := (G.v548843 alt).fintype_card_le_finrank
    rw [Fintype.card_sum] at this
    omega
  have sp : ∀ w, ∃ a b : κ → ℤ, w = ∑ i, a i • e i + ∑ i, b i • f i := fun w => by
    obtain ⟨a, b, u, rfl, hu⟩ := G.dec w
    exact ⟨a, b, by rw [full u hu, add_zero]⟩
  have hk : Fintype.card κ = g := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk (G.v548843 alt) fun w _ => by
      obtain ⟨a, b, rfl⟩ := sp w
      exact add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨.inl i, rfl⟩)) (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩)))
    rw [Fintype.card_sum] at this
    omega
  let ε := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨e ∘ ε, f ∘ ε, d ∘ ε, fun i => G.pos _, fun i j => G.w221971 _ _, fun i j => G.w511031 _ _,
    fun i j => by simp [G.w160708], fun w => ?_⟩
  obtain ⟨a, b, rfl⟩ := sp w
  exact ⟨a ∘ ε, b ∘ ε, by rw [← ε.sum_comp, ← ε.sum_comp]; rfl⟩

end

theorem w948959 (k : w513566 Λ) (h : H.PosDef) (h₁ : ∀ l ∈ Λ,
    ∀ l' ∈ Λ, ∃ n : ℤ, (w202013 H l l').im = n) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (m : ℕ) (x : ℝ), w021954 Ω ∧ N.det ≠ 0 ∧ m ≠ 0 ∧
      (∀ a, N *ᵥ w635763 Ω a ∈ Λ → a ∈ w872015 g) ∧ (∀ a ∈ w872015 g,
        N *ᵥ w635763 Ω (m • a) ∈ Λ) ∧
      (∀ a b, w040172 a b = x * (w202013 H (N *ᵥ w635763 Ω a)
        (N *ᵥ w635763 Ω b)).im) ∧
      ((∀ p : ℕ, p.Prime → ∀ l ∈ Λ, (∀ l' ∈ Λ, ∃ n : ℤ, (w202013 H l l').im = p * n) →
        ∃ l' ∈ Λ, l = p • l') → m = 1 ∧ x = 1) := by
  classical
  let L := AddSubgroup.toIntSubmodule Λ
  have : DiscreteTopology L := k.1
  have : IsZLattice ℝ L := ⟨k.2⟩
  let E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun z y => (w202013 H z y).im)
    (fun _ _ _ => by simp [w202013, mulVec_add]) (fun _ _ _ => by
      simp [w202013, mulVec_smul])
    (fun _ _ _ => by simp [w202013]) (fun _ _ _ => by simp [w202013])
  have hE : ∀ z y, (w202013 H z y).im = E z y := fun _ _ => rfl
  have alt : ∀ z y, E z y = -E y z := fun z y => by
    have : w202013 H z y = star (w202013 H y z) := by
      simp only [w202013]
      rw [← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec, h.1.eq]
    rw [← hE, ← hE, this]; simp
  choose B hB using fun x y : L => h₁ x x.2 y y.2
  simp only [hE] at hB ⊢
  let β : L →ₗ[ℤ] L →ₗ[ℤ] ℤ := LinearMap.mk₂ ℤ B
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB]))
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB, -zsmul_eq_mul]; simp))
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB]))
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB, -zsmul_eq_mul]; simp))
  replace hB : ∀ x y : L, E x y = β x y := hB
  obtain ⟨e, f, d, d0, w221971, w511031, w160708, sp⟩ := w977457 (g := g) (β := β)
    (fun u v => Int.cast_injective (α := ℝ) (by rw [Int.cast_neg, ← hB, ← hB, alt])) (fun u hu => by
      have h1 : E u = 0 := LinearMap.ext_on k.2 fun y hy => by
        simpa [hu] using hB u ⟨y, hy⟩
      apply Subtype.ext
      by_contra h0
      have h2 := h.dotProduct_mulVec_pos h0
      have h3 : (w202013 H u (Complex.I • u.1)).im = 0 := LinearMap.congr_fun h1 _
      simp only [w202013, star_smul, smul_dotProduct] at h3
      exact (Complex.pos_iff.1 h2).1.ne' (by simpa using h3))
    (by rw [ZLattice.rank ℝ, Module.finrank_pi_fintype]; simp [mul_comm])
  have d1 : ∀ i, (d i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (d0 i)
  let x : Fin g → Fin g → ℂ := fun i => e i
  let y : Fin g → Fin g → ℂ := fun i => (d i : ℝ)⁻¹ • (f i).1
  have w351761 : ∀ i j, E (x i) (x j) = 0 := fun i j => by simp [x, hB, w221971]
  have w580876 : ∀ i j, E (y i) (y j) = 0 := fun i j => by simp [y, hB, w511031]
  have w037897 : ∀ i j, E (x i) (y j) = if i = j then 1 else 0 := fun i j => by
    simp only [x, y, map_smul, hB, w160708]
    split_ifs with c <;> simp [c, d1]
  have yx : ∀ i j, E (y i) (x j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, w037897]; split_ifs <;> simp
  have gram : ∀ (x y : Fin g → Fin g → ℂ) i j, (((of y)ᵀᴴ * H * (of x)ᵀ) i j).im = E (x j) (y i) :=
    fun x y i j => by
      rw [← hE, Matrix.mul_assoc]
      simp [w202013, mul_apply, dotProduct, mulVec]
  obtain ⟨n0, sg⟩ := w085915 (N := (of y)ᵀ) (E := (of x)ᵀ) h one_pos
    (fun i j => by rw [gram, w580876]) (fun i j => by rw [gram, w351761])
    (fun i j => by rw [gram, w037897]; simp only [eq_comm])
  have w328453 := mul_nonsing_inv_cancel_left _ (of x)ᵀ n0.isUnit
  generalize (of y)ᵀ⁻¹ * (of x)ᵀ = Ω at sg w328453
  have col : ∀ (x : Fin g → Fin g → ℂ) (a : Fin g → ℝ), (of x)ᵀ *ᵥ w903786 a = ∑ i,
    a i • x i :=
    fun x a => by
      ext i
      simp [mulVec, dotProduct, w903786, mul_comm]
  have pl : ∀ a, (of y)ᵀ *ᵥ w635763 Ω a = ∑ i, a.1 i • x i + ∑ i, a.2 i • y i := fun a => by
    rw [w635763, mulVec_add, mulVec_mulVec, w328453, col, col]
  have w539071 : Function.Injective (of y)ᵀ.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 n0.isUnit)
  refine ⟨Ω, (of y)ᵀ, ∏ i, d i, 1, sg, n0, Finset.prod_ne_zero_iff.2 fun i _ => d0 i,
    fun a ha => ?_, fun a ha => ?_, fun a b => ?_, fun u => ⟨Finset.prod_eq_one fun i _ => ?_, rfl⟩⟩
  · obtain ⟨s, t, w573381⟩ := sp ⟨_, ha⟩
    have : (of y)ᵀ *ᵥ w635763 Ω a = (of y)ᵀ *ᵥ w635763 Ω (w099752 (s, fun i =>
      t i * d i)) := by
      refine (congrArg Subtype.val w573381).trans ?_
      rw [pl]
      simp [w099752, x, y, smul_smul, d1, Int.cast_smul_eq_zsmul]
    rw [w723613 sg (w539071 this)]
    exact AddSubgroup.subset_closure ⟨_, rfl⟩
  · induction ha using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨l, rfl⟩ := ha
      rw [pl]
      refine add_mem (sum_mem fun i _ => ?_) (sum_mem fun i _ => ?_)
      · convert Λ.zsmul_mem (e i).2 ((∏ i, d i : ℕ) * l.1 i) using 1
        rw [← Int.cast_smul_eq_zsmul ℝ]
        simp [w099752, x]
      · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
        convert Λ.zsmul_mem (f i).2 (c * l.2 i) using 1
        rw [← Int.cast_smul_eq_zsmul ℝ, hc, smul_smul]
        congr 1
        have := d1 i
        simp [w099752]
        field_simp
    | zero => rw [smul_zero, pl]; simp
    | add a b _ _ ha hb => rw [smul_add, w489543, mulVec_add]; exact add_mem ha hb
    | neg a _ ha =>
      rw [smul_neg, w130166, mulVec_neg]; exact neg_mem ha
  · simp [pl, w040172, LinearMap.sum_apply, w351761, w580876, w037897, yx, dotProduct, mul_comm,
      sub_eq_add_neg]
  · by_contra c
    obtain ⟨p, hp, q, hq⟩ := Nat.exists_prime_and_dvd c
    obtain ⟨l, hl, k⟩ := u p hp _ (e i).2 fun l hl => by
      obtain ⟨s, t, w573381⟩ := sp ⟨l, hl⟩
      refine ⟨q * t i, (hB (e i) ⟨l, hl⟩).trans ?_⟩
      simp [w573381, w221971, w160708, hq]
      ring
    obtain ⟨s, t, w573381⟩ := sp ⟨l, hl⟩
    have := w160708 i i
    rw [show e i = p • ⟨l, hl⟩ from Subtype.ext k, w573381] at this
    replace this : (p * s i - 1 : ℤ) * d i = 0 := by
      simp [LinearMap.sum_apply, w511031, w160708] at this
      linear_combination this
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.1 ⟨s i, (sub_eq_zero.1 ((mul_eq_zero.1
      this).resolve_right (Nat.cast_ne_zero.2 (d0 i)))).symm⟩)

end w403962.w732699.v935882

end
