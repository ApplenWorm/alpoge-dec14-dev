module

public import P.M58807
public import P.M43096
public import P.M14086
public import P.M58280
public import P.M57704
public import P.M91822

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

private theorem w670797 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  change (Int.castRingHom (ZMod p)).mapMatrix g.1 * (Int.castRingHom (ZMod p)).mapMatrix (g⁻¹).1 = 1
  rw [← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, map_one]

private theorem w079976 (hψ : ψ.w231743 t) : ψ.v142131.w231743 t := by
  exact hψ.v179057

private theorem w093582 {h : ℝ} (hh : 0 < h) {d : ℕ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * qParam h τ ^ m) 0) (n : ℕ) : d n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ τ : ℍ,
        HasSum (fun m => d (m + n) • qParam h τ ^ m) ((fun _ : ℍ => (0 : ℂ)) τ) := by
      intro τ
      have hq : qParam h τ ≠ 0 := qParam_ne_zero _
      have h1 := (hasSum_nat_add_iff' n).mpr (hd τ)
      have hs : ∑ i ∈ Finset.range n, d i * qParam h τ ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [hs, sub_zero] at h1
      have h2 := h1.mul_left ((qParam h τ ^ n)⁻¹)
      rw [mul_zero] at h2
      convert h2 using 1
      funext m
      rw [smul_eq_mul, pow_add]
      field_simp
    have ht := tendsto_atImInfty_of_hasSum_qExpansion hh key
    simpa using tendsto_nhds_unique ht tendsto_const_nhds

private theorem w780882 {h : ℝ} (hh : 0 < h) {d e : ℕ → ℂ} {G : ℍ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * qParam h τ ^ m) (G τ))
    (he : ∀ τ : ℍ, HasSum (fun m => e m * qParam h τ ^ m) (G τ)) : d = e := by
  funext n
  refine sub_eq_zero.mp (w093582 hh (d := fun m => d m - e m)
    (fun τ => ?_) n)
  simpa [sub_mul] using (hd τ).sub (he τ)

private theorem w747689 {r A : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → ℂ}
    (hb : ∀ i, w935909 p A (b i) (β i)) {g : ℍ → ℂ} {γ : ℕ → ℂ} (hg : w935909 p A g γ)
    (hmem : g ∈ Submodule.span ℂ (Set.range b)) : γ ∈ Submodule.span ℂ (Set.range β) := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hγ : γ = ∑ i, a i • β i := by
    refine w780882 hp hg.2 (fun τ => ?_)
    have := hasSum_sum fun i (_ : i ∈ Finset.univ) => ((hb i).2 τ).mul_left (a i)
    convert this using 1
    · funext k
      rw [Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    · rw [← ha, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [hγ]
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨a, rfl⟩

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

private theorem w266744 {r : ℕ} {G : Fin r → Fin r → ℍ → ℂ} (hG : ∀ i i', MDiff (G i i')) :
    MDiff fun τ => ∑ i, ∑ i', G i i' τ := by
  have h : (fun τ => ∑ i, ∑ i', G i i' τ) = ∑ i, ∑ i', G i i' := by
    funext τ
    simp only [Finset.sum_apply]
  rw [h]
  exact MDifferentiable.sum fun i _ => MDifferentiable.sum fun i' _ => hG i i'

private noncomputable def v798633 : ℕ × ℕ ≃ (Fin 2 →₀ ℕ) :=
  ((Finsupp.equivFunOnFinite).trans (finTwoArrowEquiv ℕ)).symm

private theorem v807440 (k l : ℕ) :
    v798633 (k, l) = Finsupp.single 0 k + Finsupp.single 1 l := by
  ext i
  fin_cases i <;> simp [v798633]

private noncomputable def w098999 (S : v167553 p → MvPowerSeries (Fin 2) (w012249 p))
    (ψ : v167553 p) (k l : ℕ) : w012249 p :=
  MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ)

theorem w778826.w803742 (hF : w286646) (H : w778826 t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : v167553 p, ψ.w231743 t → ∀ k, w378477 k c ψ m₀ N₀ ≤ A) :
    ∃ (w785338 : v167553 p → ℕ → ℍ → ℂ) (S : v167553 p → MvPowerSeries (Fin 2) (w012249 p))
      (K r : ℕ) (e : Fin r ≃ {ψ : v167553 p // ψ.w231743 t} × Fin (K + 1)) (n : ℕ)
      (m : v167553 p → Fin r → Fin r → w012249 p) (R : v167553 p → ℍ → ℍ → ℂ), 0 < n ∧
      ∀ ψ : v167553 p, ψ.w231743 t → w192343 A (w189312 c ψ m₀ N₀) (S ψ) ∧
        (∀ k, w935909 p A (w785338 ψ k) fun j =>
          ((MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 j) (S ψ) :
            w012249 p) : ℂ)) ∧
        (∀ (g : SL(2, ℤ)) (k : ℕ) τ, w785338 (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
          if (k : ℤ) < w274780 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            w274780 c ψ m₀ N₀ then 0
          else w785338 ψ ((k : ℤ) - (w274780 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            w274780 c ψ m₀ N₀)).toNat τ) ∧
        (∀ k l, MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ) =
          MvPowerSeries.coeff (Finsupp.single 0 l + Finsupp.single 1 k) (S ψ.v142131)) ∧
        (∀ k l, ∑ i, ∑ i', m ψ i i' *
            MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 k)
              (S (e i).1.1) *
            MvPowerSeries.coeff (Finsupp.single 0 ((e i').2 : ℕ) + Finsupp.single 1 l)
              (S (e i').1.1) =
          n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) (S ψ)) ∧
        (∀ τ₁ τ₂, n * R ψ τ₁ τ₂ = ∑ i, ∑ i', (m ψ i i' : ℂ) * w785338 (e i).1.1 (e i).2 τ₁ *
          w785338 (e i').1.1 (e i').2 τ₂) ∧
        (∀ τ₁ τ₂ : ℍ, HasSum (fun k => w785338 ψ k τ₂ * qParam p τ₁ ^ k) (qParam p τ₁ ^ A * R ψ τ₁ τ₂)) ∧
        (∀ τ₁ τ₂ : ℍ, HasSum (fun l => w785338 ψ.v142131 l τ₁ * qParam p τ₂ ^ l)
          (qParam p τ₂ ^ A * R ψ τ₁ τ₂)) ∧
        ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → w949631 τ₁ ≠ w949631 τ₂ →
          R ψ τ₁ τ₂ = w189312 c ψ m₀ N₀ τ₁ τ₂ := by
  classical
  obtain ⟨w785338, S, hS⟩ := H.w739607 hp ht hA
  have w911874 : ∀ ψ : v167553 p, ψ.w231743 t → ∀ k,
      w935909 p A (w785338 ψ k) fun j => (w098999 S ψ k j : ℂ) := fun ψ hψ => (hS ψ hψ).2.1
  have w829251 : ∀ ψ : v167553 p, ψ.w231743 t → ∀ (g : SL(2, ℤ)) k,
      ∃ φ : ℕ → ℂ, w935909 p A (fun τ => w785338 ψ k (g • τ)) φ := by
    intro ψ hψ g k
    have hψ' : ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ).w231743 t := w052373 g⁻¹ hψ
    have h := (hS _ hψ').2.2.1 g k
    rw [v167553.w948840, w670797, v167553.v403630] at h
    by_cases hk : (k : ℤ) < w274780 c ψ m₀ N₀ -
        w274780 c ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀
    · refine ⟨fun _ => 0, ?_⟩
      have h0 : (fun τ => w785338 ψ k (g • τ)) = fun _ => (0 : ℂ) :=
        funext fun τ => by rw [h τ, ite_eq_left hk]
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp⟩
    · have h0 : (fun τ => w785338 ψ k (g • τ)) = w785338 ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ)
          ((k : ℤ) - (w274780 c ψ m₀ N₀ -
            w274780 c ((g⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀)).toNat :=
        funext fun τ => by rw [h τ, ite_eq_right hk]
      rw [h0]
      exact ⟨_, (hS _ hψ').2.1 _⟩
  have w523915 : ∀ ψ : v167553 p, ψ.w231743 t → ∀ (g : SL(2, ℤ)),
      g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ k τ, w785338 ψ k (g • τ) = w785338 ψ k τ := by
    intro ψ hψ g hg k τ
    have h := (hS ψ hψ).2.2.1 g k τ
    rw [hg, v167553.v403630, sub_self, ite_eq_right (by omega), sub_zero, Int.toNat_natCast] at h
    exact h
  let f : {ψ : v167553 p // ψ.w231743 t} × ℕ → ℍ → ℂ := fun x => w785338 x.1.1 x.2
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) :=
    w707755 (p := p) f A (fun x g => w829251 x.1.1 x.1.2 g x.2)
      (fun x g hg τ => w523915 x.1.1 x.1.2 g hg x.2 τ)
  obtain ⟨B, w541748, w148938, w711618⟩ := exists_linearIndependent ℂ (Set.range f)
  have w351976 : B.Finite := by
    have hli : LinearIndependent ℂ (fun x : B => (⟨x.1, Submodule.subset_span (w541748 x.2)⟩ :
        Submodule.span ℂ (Set.range f))) :=
      LinearIndependent.of_comp (Submodule.span ℂ (Set.range f)).subtype w711618
    exact Set.finite_coe_iff.mp hli.finite
  have w705805 : ∀ a ∈ B, ∃ x, f x = a := fun a ha => w541748 ha
  choose idx hidx using w705805
  set K : ℕ := w351976.toFinset.sup fun a => if h : a ∈ B then (idx a h).2 else 0 with w423438
  have hK : ∀ a (h : a ∈ B), (idx a h).2 ≤ K := by
    intro a h
    have h1 := Finset.le_sup (f := fun a => if h : a ∈ B then (idx a h).2 else 0)
      (w351976.mem_toFinset.mpr h)
    simpa [h] using h1
  let e : Fin (Fintype.card ({ψ : v167553 p // ψ.w231743 t} × Fin (K + 1))) ≃
      {ψ : v167553 p // ψ.w231743 t} × Fin (K + 1) := (Fintype.equivFin _).symm
  let b : Fin (Fintype.card ({ψ : v167553 p // ψ.w231743 t} × Fin (K + 1))) → ℍ → ℂ :=
    fun i => w785338 (e i).1.1 (e i).2
  let β : Fin (Fintype.card ({ψ : v167553 p // ψ.w231743 t} × Fin (K + 1))) → ℕ → w012249 p :=
    fun i j => w098999 S (e i).1.1 (e i).2 j
  have hb : ∀ i, w935909 p A (b i) fun j => (β i j : ℂ) :=
    fun i => w911874 _ (e i).1.2 _
  have w477261 : ∀ x, f x ∈ Submodule.span ℂ (Set.range b) := by
    intro x
    have hx : f x ∈ Submodule.span ℂ B := w148938 ▸ Submodule.subset_span (Set.mem_range_self x)
    refine Submodule.span_le.mpr (fun a ha => ?_) hx
    refine Submodule.subset_span ⟨e.symm ((idx a ha).1,
      ⟨(idx a ha).2, Nat.lt_succ_of_le (hK a ha)⟩), ?_⟩
    simp only [b, Equiv.apply_symm_apply]
    exact hidx a ha
  have w908846 : ∀ ψ : v167553 p, ψ.w231743 t → ∀ k, (fun l => (w098999 S ψ k l : ℂ)) ∈
      Submodule.span ℂ (Set.range fun i l => (β i l : ℂ)) :=
    fun ψ hψ k => w747689 hb (w911874 ψ hψ k) (w477261 (⟨ψ, hψ⟩, k))
  have hswap : ∀ ψ : v167553 p, ψ.w231743 t → ∀ k l,
      w098999 S ψ k l = w098999 S ψ.v142131 l k := by
    intro ψ hψ k l
    have w293929 : ψ.v142131.w231743 t := w079976 hψ
    let E : (Fin 2 →₀ ℕ) ≃ (Fin 2 →₀ ℕ) := Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1) |>.toEquiv
    let S' : MvPowerSeries (Fin 2) (w012249 p) := fun x =>
      MvPowerSeries.coeff (E x) (S ψ.v142131)
    have hS' : w192343 A (w189312 c ψ m₀ N₀) S' := by
      obtain ⟨Y, hY⟩ := (hS _ w293929).1
      refine ⟨Y, fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
      have h := hY τ₂ τ₁ h₂ h₁ (Ne.symm hj)
      rw [← H.w319988 hF hψ τ₁ τ₂, mul_comm (qParam p τ₂)] at h
      rw [← E.hasSum_iff] at h
      convert h using 1
      funext x
      have h0 : E x 0 = x 1 := by simp [E]
      have h1 : E x 1 = x 0 := by simp [E]
      rw [Function.comp_apply, h0, h1]
      exact mul_right_comm _ _ _
    have hu := w192343.v633342 (hS ψ hψ).1 hS'
    have hE : E (Finsupp.single 0 k + Finsupp.single 1 l) =
        Finsupp.single 0 l + Finsupp.single 1 k := by
      ext i
      fin_cases i <;> simp [E]
    unfold w098999
    rw [hu, ← hE]
    rfl
  have hcol : ∀ ψ : v167553 p, ψ.w231743 t → ∀ l, (fun k => (w098999 S ψ k l : ℂ)) ∈
      Submodule.span ℂ (Set.range fun i k => (β i k : ℂ)) := by
    intro ψ hψ l
    have h := w908846 ψ.v142131 (w079976 hψ) l
    simpa only [hswap ψ hψ] using h
  obtain ⟨n, hn, m, hm⟩ := w304266 β
    (fun x : {ψ : v167553 p // ψ.w231743 t} => w098999 S x.1) (fun x k => w908846 x.1 x.2 k)
    (fun x l => hcol x.1 x.2 l)
  let m' : v167553 p → Fin _ → Fin _ → w012249 p :=
    fun ψ => if h : ψ.w231743 t then m ⟨ψ, h⟩ else 0
  have hm' : ∀ ψ : v167553 p, ψ.w231743 t → ∀ k l,
      ∑ i, ∑ i', m' ψ i i' * β i k * β i' l = n * w098999 S ψ k l := by
    intro ψ hψ k l
    simp only [m', dite_eq_left hψ]
    exact hm ⟨ψ, hψ⟩ k l
  have w618577 : ∀ ψ : v167553 p, ψ.w231743 t → ∀ k l,
      ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * β i' l = n * (w098999 S ψ k l : ℂ) := by
    intro ψ hψ k l
    have h := congrArg (fun x : w012249 p => (x : ℂ)) (hm' ψ hψ k l)
    push_cast at h
    exact h
  let R : v167553 p → ℍ → ℍ → ℂ := fun ψ τ₁ τ₂ =>
    (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ₁ * b i' τ₂
  have w143865 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have w637694 : ∀ ψ : v167553 p, ψ.w231743 t → ∀ k τ,
      (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * b i' τ = w785338 ψ k τ := by
    intro ψ hψ k τ
    have h1 := (w741008 hb (fun i i' => (m' ψ i i' : ℂ)) (fun i => (β i k : ℂ))
      τ).mul_left (n : ℂ)⁻¹
    have h3 : HasSum (fun l => (w098999 S ψ k l : ℂ) * qParam p τ ^ l)
        (qParam p τ ^ A * ((n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * β i k * b i' τ)) := by
      convert h1 using 1
      · funext l
        rw [w618577 ψ hψ k l]
        field_simp
      · ring
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h3.unique ((w911874 ψ hψ k).2 τ))
  have w598504 : ∀ ψ : v167553 p, ψ.w231743 t → ∀ l τ,
      (n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ * β i' l = w785338 ψ.v142131 l τ := by
    intro ψ hψ l τ
    have h1 := (w464013 hb (fun i i' => (m' ψ i i' : ℂ)) (fun i' => (β i' l : ℂ))
      τ).mul_left (n : ℂ)⁻¹
    have h3 : HasSum (fun k => (w098999 S ψ.v142131 l k : ℂ) * qParam p τ ^ k)
        (qParam p τ ^ A * ((n : ℂ)⁻¹ * ∑ i, ∑ i', (m' ψ i i' : ℂ) * b i τ * β i' l)) := by
      convert h1 using 1
      · funext k
        rw [← hswap ψ hψ k l, w618577 ψ hψ k l]
        field_simp
      · ring
    exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _))
      (h3.unique ((w911874 _ (w079976 hψ) l).2 τ))
  have w963747 : ∀ ψ : v167553 p, ψ.w231743 t → ∀ τ₁ τ₂ : ℍ,
      HasSum (fun k => w785338 ψ k τ₂ * qParam p τ₁ ^ k) (qParam p τ₁ ^ A * R ψ τ₁ τ₂) := by
    intro ψ hψ τ₁ τ₂
    have h := (w464013 hb (fun i i' => (m' ψ i i' : ℂ)) (fun i' => b i' τ₂) τ₁).mul_left
      (n : ℂ)⁻¹
    convert h using 1
    · funext k
      rw [← w637694 ψ hψ k τ₂]
      ring
    · simp only [R]
      ring
  have w480227 : ∀ ψ : v167553 p, ψ.w231743 t → ∀ τ₁ τ₂ : ℍ,
      HasSum (fun l => w785338 ψ.v142131 l τ₁ * qParam p τ₂ ^ l) (qParam p τ₂ ^ A * R ψ τ₁ τ₂) := by
    intro ψ hψ τ₁ τ₂
    have h := (w741008 hb (fun i i' => (m' ψ i i' : ℂ)) (fun i => b i τ₁) τ₂).mul_left
      (n : ℂ)⁻¹
    convert h using 1
    · funext l
      rw [← w598504 ψ hψ l τ₁]
      ring
    · simp only [R]
      ring
  have w752278 : ∀ ψ : v167553 p, ψ.w231743 t → ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      w949631 τ₁ ≠ w949631 τ₂ → R ψ τ₁ τ₂ = w189312 c ψ m₀ N₀ τ₁ τ₂ := by
    intro ψ hψ
    obtain ⟨Y, hY⟩ := (hS ψ hψ).1
    refine ⟨Y, fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
    have h := (v798633.hasSum_iff.mpr (hY τ₁ τ₂ h₁ h₂ hj)).prod_fiberwise
      (g := fun k => qParam p τ₁ ^ k * (qParam p τ₂ ^ A * w785338 ψ k τ₂)) (fun k => by
        have h0 := ((w911874 ψ hψ k).2 τ₂).mul_left (qParam p τ₁ ^ k)
        convert h0 using 1
        funext l
        simp only [Function.comp_apply, v807440, w098999, Finsupp.add_apply,
          Finsupp.single_apply]
        simp
        ring)
    have h' := (w963747 ψ hψ τ₁ τ₂).mul_left (qParam p τ₂ ^ A)
    have w573381 := h.unique (by convert h' using 1; funext k; ring)
    have hq : (qParam p τ₁ * qParam p τ₂) ^ A ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (qParam_ne_zero _) (qParam_ne_zero _))
    refine mul_left_cancel₀ hq ?_
    rw [w573381]
    ring
  have w424745 : ∀ ψ : v167553 p, (∀ τ₂, MDiff fun τ₁ => R ψ τ₁ τ₂) ∧ ∀ τ₁, MDiff (R ψ τ₁) := by
    intro ψ
    refine ⟨fun τ₂ => ?_, fun τ₁ => ?_⟩
    · exact mdifferentiable_const.mul (w266744 fun i i' =>
        (mdifferentiable_const.mul (hb i).1).mul mdifferentiable_const)
    · exact mdifferentiable_const.mul (w266744 fun i i' =>
        mdifferentiable_const.mul (hb i').1)
  refine ⟨w785338, S, K, _, e, n, m', R, hn, fun ψ hψ => ⟨(hS ψ hψ).1, (hS ψ hψ).2.1, (hS ψ hψ).2.2.1,
    hswap ψ hψ, hm' ψ hψ, fun τ₁ τ₂ => ?_, w963747 ψ hψ, w480227 ψ hψ,
    H.w246866 hψ (w424745 ψ).1 (w424745 ψ).2 (w752278 ψ hψ)⟩⟩
  exact mul_inv_cancel_left₀ w143865 _

theorem w778826.w354140 (hF : w286646) (H : w778826 t N₀ m₀ c F) (hp : 37 ≤ p)
    (ht : t ≠ 0) {A : ℕ} (hA : ∀ ψ : v167553 p, ψ.w231743 t → ∀ k, w378477 k c ψ m₀ N₀ ≤ A) :
    ∃ (r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → w012249 p) (n : ℕ)
      (m : v167553 p → Fin r → Fin r → w012249 p) (R : v167553 p → ℍ → ℍ → ℂ),
      0 < n ∧ (∀ i, w935909 p A (b i) fun k => β i k) ∧
      (∀ (ψ : v167553 p) τ₁ τ₂, ψ.w231743 t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂) ∧
      ∀ ψ : v167553 p, ψ.w231743 t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → w949631 τ₁ ≠ w949631 τ₂ →
        R ψ τ₁ τ₂ = w189312 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨w785338, S, K, r, e, n, m, R, hn, h⟩ := H.w803742 hF hp ht hA
  refine ⟨r, fun i => w785338 (e i).1.1 (e i).2, fun i j =>
    MvPowerSeries.coeff (Finsupp.single 0 ((e i).2 : ℕ) + Finsupp.single 1 j) (S (e i).1.1),
    n, m, R,
    hn, fun i => (h _ (e i).1.2).2.1 _, fun ψ τ₁ τ₂ hψ => (h ψ hψ).2.2.2.2.2.1 τ₁ τ₂,
    fun ψ hψ => (h ψ hψ).2.2.2.2.2.2.2.2⟩

end w461327.E
