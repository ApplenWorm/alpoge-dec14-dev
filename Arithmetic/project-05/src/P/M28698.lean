module
public import P.M77372
public import P.M70510
public import P.M62304
public import P.M75301
public import P.M42101
public import P.M01468

@[expose] public section

noncomputable section
namespace w387988.w430892.w628948
open MvPolynomial

theorem w153399 {E K : Type} [Field E] [Field K] [Algebra E K] {g m p : ℕ}
    (e : Fin m → Fin g → E) (lam : Fin p → Fin g → E)
    (w629422 : ∀ t : Fin g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    (t : Fin g → K) (ht : ∀ i, ∑ a, lam i a • t a = 0) :
    t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := by
  classical
  obtain ⟨p', w952561, w078144⟩ := w711204.w154901 (K := K) e
  refine (w078144 t).1 fun i' => ?_
  let w925012 : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ a, lam i a • LinearMap.proj a
  let w871030 : (Fin g → E) →ₗ[E] E := ∑ a, w952561 i' a • LinearMap.proj a
  have w441061 : ⨅ i, LinearMap.ker (w925012 i) ≤ LinearMap.ker w871030 := by
    intro s hs
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hs ⊢
    have hs' : ∀ i, ∑ a, lam i a * s a = 0 := fun i => by simpa [w925012] using hs i
    have hK := (w078144 fun a => algebraMap E K (s a)).2 (w711204.w563119 (w629422 s hs')) i'
    simp only [Algebra.smul_def, ← map_mul, ← map_sum] at hK
    simpa [w871030] using (algebraMap E K).injective (hK.trans (map_zero _).symm)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker w441061)
  have w639332 : ∀ a, w952561 i' a = ∑ i, μ i * lam i a := by
    intro a
    have := congrArg (fun F : (Fin g → E) →ₗ[E] E => F (Pi.single a 1)) hμ
    simpa [w871030, w925012, Pi.single_apply] using this.symm
  simp_rw [w639332, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.smul_sum, ht]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}

theorem w577014 {E L : Type} [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] (lam : Fin ω.g → E) (o : Fin (r + 1)) (x : Fin (r + 1) → L) (D : L → L) :
    ∑ a, lam a • ω.v080867 a o x D = ∑ l, (∑ a, lam a • aeval x (ω.c a o l)) * D (x l) := by
  simp only [w473788.v080867, Finset.smul_sum, Finset.sum_mul, smul_mul_assoc]
  exact Finset.sum_comm

theorem w864281 {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L')
    {o : Fin (r + 1)} {x : Fin (r + 1) → L} (h : ω.w402805 o x) : ω.w402805 o fun l => f (x l) :=
  ⟨h.1, show f (x o) = 1 by rw [h.2.1, map_one], fun i => by rw [w883088.w075495, h.2.2 i, map_zero]⟩

theorem w319597 {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L')
    (a : Fin ω.g) (o : Fin (r + 1)) (x : Fin (r + 1) → L) (D : L → L) (D' : L' → L')
    (h : ∀ l, D' (f (x l)) = f (D (x l))) : ω.v080867 a o (fun l => f (x l)) D' = f (ω.v080867 a o x D) := by
  simp only [w473788.v080867, h, w883088.w075495, map_sum, map_mul]

def v945222 {E L : Type} [Field E] [Field L] [Algebra E L] (x : L) : Derivation E L L →ₗ[L] L where
  toFun D := D x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem v674336 {E L : Type} [Field E] [Field L] [Algebra E L] (x : L) (D : Derivation E L L) :
    v945222 x D = D x := rfl

theorem w268920 {E L : Type} [Field E] [Field L] [Algebra E L] {m : ℕ} (c : Fin m → L)
    (D : Fin m → Derivation E L L) (x : L) : (∑ j, c j • D j) x = ∑ j, c j * D j x := by
  rw [← v674336, map_sum]
  rfl

theorem w870010 {E K K₂ : Type} [Field E] [CharZero E] [Field K] [Field K₂] [Algebra k E]
    [Algebra E K] [Algebra k K] [IsScalarTower k E K] [Algebra E K₂] [Algebra k K₂] [IsScalarTower k E K₂]
    (i' : K →ₐ[E] K₂) (lam : Fin ω.g → E) {o : Fin (r + 1)} {β : Fin (r + 1) → K}
    (h1 : ∀ D : Derivation E K K, ∑ a, lam a • ω.v080867 a o β D = 0) (D : Derivation E K₂ K₂) :
    ∑ a, lam a • ω.v080867 a o (fun l => i' (β l)) D = 0 := by
  obtain ⟨h, -, w487369⟩ := w097315 (E := E) β
  have w428092 : ∀ q : MvPolynomial (Fin (r + 1)) k, aeval (fun l => i' (β l)) q = i' (aeval β q) := fun q =>
    w883088.w075495 (i'.restrictScalars k) β q
  let a : Fin (r + 1) → (⊤ : Subalgebra E K) := fun l => ⟨∑ a, lam a • aeval β (ω.c a o l), trivial⟩
  have ha : ∀ D₀ : Derivation E K K, ∑ l, (a l : K) * D₀ (β l) = 0 := fun D₀ =>
    (w577014 lam o β D₀).symm.trans (h1 D₀)
  have := w487369 ⊤ (fun _ => trivial) (fun _ => trivial) a ha K₂ (i'.comp Subalgebra.topEquiv.toAlgHom) D
  rw [w577014]
  simpa [a, w428092, map_sum] using this

theorem w236424 {E K₂ : Type} [Field E] [Field K₂] [Algebra k E] [Algebra k K₂] [Algebra E K₂]
    [IsScalarTower k E K₂] {m p m' : ℕ} (e : Fin m → Fin ω.g → E) (lam : Fin p → Fin ω.g → E)
    (w629422 : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    (o' : Fin (r + 1)) (z' : Fin (r + 1) → K₂) (σ : Fin m' → Fin (r + 1)) (D' : Fin m → Derivation E K₂ K₂)
    (w441061 : ∀ D : Derivation E K₂ K₂, (∀ a, ω.v080867 a o' z' D = 0) → ∀ l, D (z' l) = 0)
    (w334929 : ∀ j a, ω.v080867 a o' z' (D' j) = -algebraMap E K₂ (e j a))
    (hσ : ∀ α : Fin m → K₂, (∀ s, ∑ j, α j * D' j (z' (σ s)) = 0) → ∀ l, ∑ j, α j * D' j (z' l) = 0)
    (l : Fin (r + 1)) :
    ∃ (A : Fin p → K₂) (B : Fin m' → K₂), ∀ D : Derivation E K₂ K₂,
      D (z' l) = ∑ j, A j * ∑ a, lam j a • ω.v080867 a o' z' D + ∑ s, B s * D (z' (σ s)) := by
  classical
  let w158220 : Fin ω.g → Derivation E K₂ K₂ →ₗ[K₂] K₂ := fun a => ∑ l, aeval z' (ω.c a o' l) • v945222 (z' l)
  have w861073 : ∀ a D, w158220 a D = ω.v080867 a o' z' D := fun a D => by
    simp [w158220, v674336, w473788.v080867, smul_eq_mul]
  let θ : Fin p → Derivation E K₂ K₂ →ₗ[K₂] K₂ := fun j => ∑ a, algebraMap E K₂ (lam j a) • w158220 a
  have hθ : ∀ j D, θ j D = ∑ a, lam j a • ω.v080867 a o' z' D := fun j D => by
    simp [θ, w861073, Algebra.smul_def]
  let w925012 : Fin p ⊕ Fin m' → Derivation E K₂ K₂ →ₗ[K₂] K₂ := Sum.elim θ fun s => v945222 (z' (σ s))
  have key : v945222 (z' l) ∈ Submodule.span K₂ (Set.range w925012) := by
    refine mem_span_of_iInf_ker_le_ker fun D hD => ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hD
    have w961299 : ∀ j, ∑ a, lam j a • ω.v080867 a o' z' D = 0 := fun j => (hθ j D).symm.trans (hD (Sum.inl j))
    obtain ⟨α', hα'⟩ := (Submodule.mem_span_range_iff_exists_fun K₂).1
      (w153399 e lam w629422 (fun a => ω.v080867 a o' z' D) w961299)
    have w579418 : ∀ l, D (z' l) + ∑ j, α' j * D' j (z' l) = 0 := by
      have hk := w441061 (D + ∑ j, α' j • D' j) fun a => by
        rw [← w861073 a, map_add, map_sum]
        simp only [map_smul]
        simp only [w861073, w334929, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
        have h3 := congrFun hα' a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
        rw [← h3, add_neg_cancel]
      intro l
      have h := hk l
      rwa [Derivation.add_apply, w268920] at h
    have hs : ∀ s, ∑ j, α' j * D' j (z' (σ s)) = 0 := fun s => by
      have h := w579418 (σ s)
      rwa [show D (z' (σ s)) = 0 from hD (Sum.inr s), zero_add] at h
    rw [LinearMap.mem_ker, v674336]
    have h := w579418 l
    rwa [hσ α' hs l, add_zero] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K₂).1 key
  refine ⟨fun j => c (Sum.inl j), fun s => c (Sum.inr s), fun D => ?_⟩
  have w911673 := congrArg (fun F : Derivation E K₂ K₂ →ₗ[K₂] K₂ => F D) hc
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Fintype.sum_sum_type, w925012,
    Sum.elim_inl, Sum.elim_inr, hθ, v674336, smul_eq_mul] at w911673
  exact w911673.symm

theorem w278811 (hρ : v178736 ρ) (G : ω.w606158) (w217862 : ω.v862333)
    {E K K₀ : Type} [Field E] [IsAlgClosed E] [CharZero E] [Field K] [Field K₀] [Algebra k E] [Algebra E K]
    [Algebra k K] [IsScalarTower k E K] [Algebra E K₀] [Algebra k K₀] [IsScalarTower k E K₀]
    {m p : ℕ} (e : Fin m → Fin ω.g → E) (lam : Fin p → Fin ω.g → E)
    (w629422 : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    {o : Fin (r + 1)} {β : Fin (r + 1) → K} (hβ : ω.w402805 o β)
    (h1 : ∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.v080867 a o β D = 0)
    (h2 : ∀ j, ∃ D : Derivation E K K, ∀ a, ω.v080867 a o β D = algebraMap E K (e j a))
    {w737203 : Fin (r + 1)} {ζ : Fin (r + 1) → K₀} (hζ : ω.w402805 w737203 ζ) :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra k K₂) (_ : Algebra E K₂) (_ : IsScalarTower k E K₂)
      (i : K₀ →ₐ[E] K₂) (β₂ z' : Fin (r + 1) → K₂) (o' : Fin (r + 1)) (j₀ : Fin G.n) (m' : ℕ)
      (σ : Fin m' → Fin (r + 1)) (A : Fin (r + 1) → Fin p → K₂) (B : Fin (r + 1) → Fin m' → K₂),
      ω.w402805 o β₂ ∧ ω.w402805 o' z' ∧
      (∀ (D : Derivation E K₂ K₂) i, ∑ a, lam i a • ω.v080867 a o β₂ D = 0) ∧
      aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ o') ≠ 0 ∧
      (∀ l, z' l * aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ o') =
        aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ l)) ∧
      Function.Injective (eval₂Hom (i : K₀ →+* K₂) fun s => z' (σ s)) ∧
      ∀ (D : Derivation E K₂ K₂) l, D (z' l) =
        ∑ i, A l i * ∑ a, lam i a • ω.v080867 a o' z' D + ∑ s, B l s * D (z' (σ s)) := by
  classical
  obtain ⟨K₂, _, _, _, _, i, i', w855606⟩ := w347457 k E K₀ K
  choose w665140 w319989 using h2
  choose D' w008639 w407037 using fun j => w855606 (w665140 j)
  set ζ₂ : Fin (r + 1) → K₂ := fun l => i (ζ l)
  set β₂ : Fin (r + 1) → K₂ := fun l => i' (β l)
  have hζ₂ : ω.w402805 w737203 ζ₂ := w864281 (i.restrictScalars k) hζ
  have w791227 : ω.w402805 o β₂ := w864281 (i'.restrictScalars k) hβ
  have hB : ∀ (D : Derivation E K₂ K₂) j, ∑ a, lam j a • ω.v080867 a o β₂ D = 0 := fun D j =>
    w870010 i' (lam j) (h1 · j) D
  have hint : ∀ {o : Fin (r + 1)} {x : Fin (r + 1) → K₂}, ω.w402805 o x → w728480 ω.Λ x :=
    fun h => ⟨_, h.1, by rw [h.2.1]; exact one_ne_zero⟩
  obtain ⟨w861651, w144009⟩ := w473788.v294081.w345183 (ω := ω) hρ hζ₂.2.2 (hint hζ₂)
  obtain ⟨PB, w982678⟩ := w473788.v294081.w345183 (ω := ω) hρ w791227.2.2 (hint w791227)
  obtain ⟨j₀, l₀, w713276⟩ := G.complete K₂ w861651 PB ζ₂ β₂ w144009 w982678
  set lv : Fin (r + 1) → K₂ := fun l => aeval (Sum.elim ζ₂ β₂) (G.law j₀ l)
  have hsub : ((G.group K₂).sub w861651 PB).v753664 lv := G.sound K₂ w861651 PB ζ₂ β₂ w144009 w982678 j₀ l₀ w713276
  obtain ⟨o', w478767, ho'⟩ := hsub.v283658
  set z' : Fin (r + 1) → K₂ := (lv o')⁻¹ • lv
  have w174339 : ((G.group K₂).sub w861651 PB).v753664 z' := hsub.smul (inv_ne_zero ho')
  have w347195 : ω.w402805 o' z' := ⟨w478767, by simp [z', ho'], w174339.v754373 hρ⟩
  have hinv : ∀ (D : Derivation E K₂ K₂) a, ω.v080867 a o' z' D = ω.v080867 a w737203 ζ₂ D - ω.v080867 a o β₂ D :=
    fun D a => G.invariant K₂ w861651 PB ζ₂ β₂ z' w737203 o o' w144009 w982678 w174339 hζ₂ w791227 w347195 a (D.restrictScalars k)
  have w334929 : ∀ j a, ω.v080867 a o' z' (D' j) = -algebraMap E K₂ (e j a) := by
    intro j a
    have w573381 := w319597 (ω := ω) (i'.restrictScalars k) a o β (w665140 j) (D' j) (fun l => w407037 j (β l))
    rw [w319989] at w573381
    rw [hinv, show ω.v080867 a o β₂ (D' j) = _ from w573381.trans (i'.commutes _)]
    simp [w473788.v080867, ζ₂, w008639]
  let w892880 : Matrix (Fin m) (Fin (r + 1)) K₂ := fun j l => D' j (z' l)
  obtain ⟨m', ev, σ, w407946, hδ, w750393⟩ :=
    w671996.w131125 (LinearMap.range (Matrix.vecMulLinear w892880))
  choose α hα using fun s => LinearMap.mem_range.1 (w407946 s)
  let D'' : Fin m' → Derivation E K₂ K₂ := fun s => ∑ j, α s j • D' j
  have w580981 : ∀ s l, D'' s (z' l) = ev s l := by
    intro s l
    rw [← hα s, w268920]
    rfl
  have w193794 : ∀ s a, D'' s (i a) = 0 := by
    intro s a
    simp [D'', w268920, w008639]
  have hinj : Function.Injective (eval₂Hom (i : K₀ →+* K₂) fun s => z' (σ s)) :=
    w203524 i _ D'' w193794 fun s s' => by rw [w580981]; exact hδ s s'
  have hσ : ∀ α : Fin m → K₂, (∀ s, ∑ j, α j * D' j (z' (σ s)) = 0) → ∀ l, ∑ j, α j * D' j (z' l) = 0 := by
    intro α hs l
    have h5 := w750393 (Matrix.vecMulLinear w892880 α) ⟨α, rfl⟩
    have h0 : ∀ s, Matrix.vecMulLinear w892880 α (σ s) = 0 := hs
    simp only [h0, zero_smul, Finset.sum_const_zero] at h5
    exact congrFun h5 l
  choose A B hAB using w236424 e lam w629422 o' z' σ D'
    (fun D h l => w217862 K₂ o' z' w347195 (D.restrictScalars k) h l) w334929 hσ
  refine ⟨K₂, inferInstance, inferInstance, inferInstance, inferInstance, i, β₂, z', o', j₀, m', σ,
    A, B, w791227, w347195, hB, ho', fun l => ?_, hinj, fun D l => hAB l D⟩
  show (lv o')⁻¹ * lv l * lv o' = lv l
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ ho', one_mul]

end w387988.w430892.w628948
