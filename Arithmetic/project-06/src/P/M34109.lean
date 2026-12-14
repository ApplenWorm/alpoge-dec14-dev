module

public import P.M36975
public import P.M56013
public import P.M62849
public import P.M58280
public import P.M18020

@[expose] public section

namespace w461327.E
open w387988 hiding w708722 w778826 w205162 w603106 w687274 w693188 w070543 w177813 w025190
  w520912 w189312 w274780 w378477 w806003 w793129 w335448 w121813 w699184

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : v167553 p → w892617 p → ℍ → ℂ} {ψ : v167553 p}

private theorem w604190 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).det = 1
  rw [← RingHom.map_det, g.2, map_one]

private theorem w052373 (g : SL(2, ℤ)) (hψ : ψ.w231743 t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).w231743 t := by
  exact hψ.v276258 g

private theorem w082819 (g : SL(2, ℤ)) (hψ : ψ.w231743 t) :
    (ψ * g.1.map ((↑) : ℤ → ZMod p)).w231743 t := by
  exact hψ.right (by simp [w604190])

private theorem w670797 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  change (Int.castRingHom (ZMod p)).mapMatrix g.1 * (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1 = 1
  rw [← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, map_one]

private theorem w598379 (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).adjugate = (g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  change ((Int.castRingHom (ZMod p)).mapMatrix g.1).adjugate =
    (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1
  rw [← RingHom.map_adjugate, Matrix.SpecialLinearGroup.coe_inv]

private theorem w079976 (hψ : ψ.w231743 t) : ψ.v142131.w231743 t := by
  exact hψ.v179057

omit [Fact p.Prime] in
private theorem w741008 {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, w935909 p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (w : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun l => (∑ i, ∑ i', M i i' * w i * β i' l) * qParam p τ ^ l)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * w i * b i' τ) := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i').2 τ).mul_left (M i i' * w i)
  convert h using 1
  · funext l
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

omit [Fact p.Prime] in
private theorem w464013 {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, w935909 p A (b i) (β i)) (M : Fin r → Fin r → ℂ) (v : Fin r → ℂ) (τ : ℍ) :
    HasSum (fun k => (∑ i, ∑ i', M i i' * β i k * v i') * qParam p τ ^ k)
      (qParam p τ ^ A * ∑ i, ∑ i', M i i' * b i τ * v i') := by
  have h := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun i' (_ : i' ∈ Finset.univ) =>
    ((hb i).2 τ).mul_left (M i i' * v i')
  convert h using 1
  · funext k
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

omit [Fact p.Prime] in
private theorem w062247 {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, w935909 p A (b i) (β i)) {M M' : Fin r → Fin r → ℂ}
    (h : ∀ k l, ∑ i, ∑ i', M i i' * β i k * β i' l = ∑ i, ∑ i', M' i i' * β i k * β i' l)
    (τ₁ τ₂ : ℍ) :
    ∑ i, ∑ i', M i i' * b i τ₁ * b i' τ₂ = ∑ i, ∑ i', M' i i' * b i τ₁ * b i' τ₂ := by
  have w908846 : ∀ k, ∑ i, ∑ i', M i i' * β i k * b i' τ₂ = ∑ i, ∑ i', M' i i' * β i k * b i' τ₂ := by
    intro k
    have h1 := w741008 hb M (fun i => β i k) τ₂
    have h2 := w741008 hb M' (fun i => β i k) τ₂
    simp only [h k] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
  have h1 := w464013 hb M (fun i' => b i' τ₂) τ₁
  have h2 := w464013 hb M' (fun i' => b i' τ₂) τ₁
  simp only [w908846] at h1
  exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)

private theorem w625627 (e : Fin 2 →₀ ℕ) :
    Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) = e := by
  ext i
  fin_cases i <;> simp

private theorem w772048 (σ : w012249 p ≃+* w012249 p) :
    ∃ s : ZMod p, s ≠ 0 ∧ σ (w900210 p) = w900210 p ^ s.val := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hζ : ((w900210 p : w012249 p) : ℂ) = ZMod.stdAddChar (1 : ZMod p) := rfl
  have w462571 : ∀ l : ℕ, ((w900210 p : w012249 p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [hζ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  have hprim : IsPrimitiveRoot ((w900210 p : w012249 p) : ℂ) p := by
    refine ⟨by rw [w462571, ZMod.natCast_self, AddChar.map_zero_eq_one], fun l hl => ?_⟩
    rw [w462571, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).mp (ZMod.injective_stdAddChar hl)
  have w432456 : w900210 p ^ p = 1 := Subtype.ext (by push_cast; exact hprim.pow_eq_one)
  have w205544 : ((σ (w900210 p) : w012249 p) : ℂ) ^ p = 1 := by
    have h1 : σ (w900210 p) ^ p = 1 := by rw [← map_pow, w432456, map_one]
    exact_mod_cast congrArg (fun x : w012249 p => (x : ℂ)) h1
  obtain ⟨i, hi, hi'⟩ := hprim.eq_pow_of_pow_eq_one w205544
  have w107972 : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt hi
  refine ⟨(i : ZMod p), fun h0 => ?_, ?_⟩
  · have w802658 : i = 0 := by rw [← w107972, h0, ZMod.val_zero]
    subst w802658
    have h1 : σ (w900210 p)     = σ 1 := by
      refine Subtype.ext ?_
      rw [map_one, ← hi', pow_zero]
      rfl
    have h2 := σ.injective h1
    have h3 : ZMod.stdAddChar   (1 : ZMod p) = ZMod.stdAddChar (0 : ZMod p) := by
      rw [AddChar.map_zero_eq_one, ← hζ, h2]
      rfl
    exact one_ne_zero (ZMod.injective_stdAddChar h3)
  · refine Subtype.ext ?_
    rw [w107972]
    push_cast
    exact hi'.symm

theorem w823173 : w228006 := fun p _ t N₀ m₀ c F A hp ht H hA w937357 => by
  classical
  have hF := w998910
  obtain ⟨w785338, S, K, r, e, n, m, R, hn, hT⟩ := H.w803742 hF hp ht hA
  obtain ⟨G, hG, -⟩ := H.w586096 ht hA
  have w451795 : ∀ ψ : v167553 p, ψ.w231743 t → ∀ (g : SL(2, ℤ)) (k : ℕ) τ,
      w785338 (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) = w785338 ψ k τ := by
    intro ψ hψ g k τ
    have h := (hT ψ hψ).2.2.1 g k τ
    rw [H.w337006 hF hp ht hψ g, sub_self] at h
    rw [h]
    split_ifs with hk
    · exact absurd hk (not_lt.mpr (Int.natCast_nonneg k))
    · simp
  have w239453 : ∀ ψ : v167553 p, ψ.w231743 t → ∀ (g : SL(2, ℤ)) k τ,
      w785338 ψ k (g • τ) = w785338 ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) k τ := by
    intro ψ hψ g k τ
    have h := w451795 _ (w052373 g⁻¹ hψ) g k τ
    rwa [v167553.w948840, w670797, v167553.v403630] at h
  let b : Fin r → ℍ → ℂ := fun i => w785338 (e i).1.1 (e i).2
  let β : Fin r → ℕ → w012249 p := fun i j =>
    MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 j) (S (e i).1.1)
  have hb : ∀ i, w935909 p A (b i) fun j => (β i j : ℂ) := fun i => (hT _ (e i).1.2).2.1 _
  have hm : ∀ ψ : v167553 p, ψ.w231743 t → ∀ k l, ∑ i, ∑ i', m ψ i i' * β i k * β i' l =
      n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ) :=
    fun ψ hψ => (hT ψ hψ).2.2.2.2.1
  refine ⟨r, b, β, n, m, R,
    { pos := ⟨H.1, hn⟩
      pole := w937357
      expansion := hb
      w201653 := ?_
      level := ?_
      tensor := fun ψ τ₁ τ₂ hψ => (hT ψ hψ).2.2.2.2.2.1 τ₁ τ₂
      twist := ?_
      w635701 := ?_
      integral := fun ψ hψ k l => ⟨_, hm ψ hψ k l⟩
      agree := fun ψ hψ => (hT ψ hψ).2.2.2.2.2.2.2.2
      w898346 := hA
      shape := fun ψ hψ => ⟨G ψ, fun x => by
        rw [hm ψ hψ, w625627, w192343.v633342 (hT ψ hψ).1 (hG ψ hψ),
          mul_comm (G ψ)]⟩ }⟩
  ·
    intro g i
    refine ⟨e.symm (⟨(g⁻¹).1.map ((↑) : ℤ → ZMod p) * (e i).1.1, w052373 g⁻¹ (e i).1.2⟩,
      (e i).2), fun τ => ?_⟩
    simp only [b, Equiv.apply_symm_apply]
    exact w239453 _ (e i).1.2 g _ τ
  ·
    intro g i hg τ
    have h := w451795 _ (e i).1.2 g (e i).2 τ
    rwa [show g.1.map ((↑) : ℤ → ZMod p) = 1 from hg, v167553.v403630] at h
  ·
    intro σ
    obtain ⟨s, hs, hσ⟩ := w772048 σ
    let D : v167553 p → v167553 p := fun ψ => !![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]
    let D' : v167553 p → v167553 p := fun ψ => !![1, 0; 0, s] * ψ * !![1, 0; 0, s⁻¹]
    have hd₁ : (!![1, 0; 0, s⁻¹] : w892617 p) * !![1, 0; 0, s] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    have hd₂ : (!![1, 0; 0, s] : w892617 p) * !![1, 0; 0, s⁻¹] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hs]
    have w784315 : ∀ {ψ : v167553 p}, ψ.w231743 t → (D ψ).w231743 t := fun h => h.conj hs
    have w621879 : ∀ {ψ : v167553 p}, ψ.w231743 t → (D' ψ).w231743 t := fun h => (h.left (by simpa using hs)).right (by simpa using hs)
    have w704827 : ∀ ψ, D (D' ψ) = ψ := fun ψ => by
      simp only [D, D', v167553.w282707, v167553.w948840, v167553.w432082, hd₁, v167553.v403630, v167553.v642313]
    have w187625 : ∀ ψ, D' (D ψ) = ψ := fun ψ => by
      simp only [D, D', v167553.w282707, v167553.w948840, v167553.w432082, hd₂, v167553.v403630, v167553.v642313]
    let w731930 : {ψ : v167553 p // ψ.w231743 t} × Fin (K + 1) ≃
        {ψ : v167553 p // ψ.w231743 t} × Fin (K + 1) :=
      { toFun := fun x => (⟨D x.1.1, w784315 x.1.2⟩, x.2)
        invFun := fun x => (⟨D' x.1.1, w621879 x.1.2⟩, x.2)
        left_inv := fun x => Prod.ext (Subtype.ext (w187625 _)) rfl
        right_inv := fun x => Prod.ext (Subtype.ext (w704827 _)) rfl }
    let u : Equiv.Perm (Fin r) := (e.trans w731930).trans e.symm
    have hu : ∀ i, e (u i) = w731930 (e i) := fun i => by simp [u]
    have w295981 : ∀ i k, σ (β i k) = β (u i) k := by
      intro i k
      have w428092 := H.w546712 ht (e i).1.2 σ hs hσ (hT _ (e i).1.2).1
        (hT _ (w784315 (e i).1.2)).1
      simp only [β, hu]
      have h :=
        congrArg (MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 k)) w428092
      rw [MvPowerSeries.coeff_map] at h
      exact h
    refine ⟨u, w295981, fun ψ hψ => ⟨D ψ, w784315 hψ, fun τ₁ τ₂ => ?_⟩⟩
    have w811506 : (D ψ).w231743 t := w784315 hψ
    have w428092 := H.w546712 ht hψ σ hs hσ (hT ψ hψ).1 (hT _ w811506).1
    rw [(hT _ w811506).2.2.2.2.2.1 τ₁ τ₂]
    have w795422 : ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂ =
        ∑ j, ∑ j', (σ (m ψ (u.symm j) (u.symm j')) : ℂ) * b j τ₁ * b j' τ₂ :=
      Fintype.sum_equiv u _ _ fun i => Fintype.sum_equiv u _ _ fun i' => by simp
    rw [w795422]
    refine w062247 hb (fun k l => ?_) τ₁ τ₂
    have key : ∑ j, ∑ j', σ (m ψ (u.symm j) (u.symm j')) * β j k * β j' l =
        n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S (D ψ)) := by
      have h1 : ∑ j, ∑ j', σ (m ψ (u.symm j) (u.symm j')) * β j k * β j' l =
          σ (∑ i, ∑ i', m ψ i i' * β i k * β i' l) := by
        rw [map_sum]
        symm
        refine Fintype.sum_equiv u _ _ fun i => ?_
        rw [map_sum]
        refine Fintype.sum_equiv u _ _ fun i' => ?_
        simp only [Equiv.symm_apply_apply, map_mul, w295981]
      rw [h1, hm ψ hψ, map_mul, map_natCast]
      congr 1
      have h := congrArg (MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l)) w428092
      rw [MvPowerSeries.coeff_map] at h
      exact h
    have h2 := congrArg (fun x : w012249 p => (x : ℂ)) key
    have h3 := congrArg (fun x : w012249 p => (x : ℂ)) (hm _ w811506 k l)
    push_cast at h2 h3
    rw [h3, ← h2]
  ·
    suffices k : ∀ (ψ : v167553 p) (g₁ g₂ : SL(2, ℤ)) τ₁ τ₂, ψ.w231743 t →
        R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
          R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂ from fun ψ g h τ₁ τ₂ hψ =>
      (congrArg (R · τ₁ (g • τ₂)) ((v167553.w282707 _ _ ψ).trans (v167553.w422388 _ _ ψ)).symm).trans
        ((k _ h g τ₁ τ₂ (w082819 h hψ)).1.trans (k ψ h g τ₁ τ₂ hψ).2.symm)
    intro ψ g₁ g₂ τ₁ τ₂ hψ
    have w293929 : ψ.v142131.w231743 t := w079976 hψ
    constructor
    · have h1 := (hT _ (w052373 g₂ hψ)).2.2.2.2.2.2.1 τ₁ (g₂ • τ₂)
      have h2 := (hT ψ hψ).2.2.2.2.2.2.1 τ₁ τ₂
      simp only [w451795 ψ hψ g₂] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)
    · have h1 := (hT ψ hψ).2.2.2.2.2.2.2.1 (g₁ • τ₁) τ₂
      have h2 := (hT _ (w082819 g₁ hψ)).2.2.2.2.2.2.2.1 τ₁ τ₂
      have hadj : (ψ * g₁.1.map ((↑) : ℤ → ZMod p)).v142131 =
          (g₁⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ.v142131 := by
        rw [v167553.v863064, w598379]
      simp only [w239453 _ w293929 g₁, ← hadj] at h1
      exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique h2)

end w461327.E
