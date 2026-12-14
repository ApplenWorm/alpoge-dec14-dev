module

public import P.M44720
public import P.M07125
public import P.M69934
public import P.M60539
public import P.M15065

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

section Sums
variable {K : Type} [Field K] {M N P : w322504.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev w174429 (t : Matrix κ ι K) (A : ι → M.Sub Unit) : M.Sub κ :=
  ⨆ i, v747052.Sub.v345744 (fun k => t k i) (A i)

private theorem w772185 {μ : Type} [Fintype μ] {A B : M.Sub μ} (h : A ≤ B)
    (h' : w322504.w553964 B = w322504.w553964 A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (w322504.w367611 hlt).ne' h'

omit [Fintype ι] in
theorem w309777 (c : w322504.w976979 M N) (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    w322504.w553964 (w174429 t fun i => c.w779923 Unit (A i)) ≤ w322504.w553964 (w174429 t A) := by
  rw [← c.w554937 κ (w174429 t A)]
  refine w322504.w367611.monotone (iSup_le fun i => (c.map_le _ (A i)).trans ((c.w779923 κ).mono ?_))
  exact le_iSup (fun j => v747052.Sub.v345744 (fun k => t k j) (A j)) i

omit [Fintype ι] in
theorem w475181 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (r : κ' ≃ κ) (s : ι' ≃ ι)
    (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    w322504.w553964 (w174429 (t.submatrix r s) (A ∘ s)) = w322504.w553964 (w174429 t A) := by
  classical
  have hsum : w174429 (t.submatrix r s) (A ∘ s) = (w174429 t A).map (w996693 K r) := by
    rw [w174429, w174429, w322504.v818941, ← s.surjective.iSup_comp]
    refine iSup_congr fun i => ?_
    rw [v747052.Sub.v345744, v747052.Sub.v345744, v747052.Sub.v708928]
    congr 1
    ext k' u
    simp [w996693, Matrix.mul_apply]
  have w829616 : w996693 K r.symm * w996693 K r = 1 := by rw [w970506, r.self_comp_symm, w382120]
  rw [hsum, w322504.w361357 (w996693 K r) (w174429 t A), v747052.Sub.v751309 w829616, inf_bot_eq, w322504.w629957,
    add_zero]

theorem w080433 (c : w322504.w976979 M N) (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ ι [Fintype ι] (A : M.Sub ι), w322504.w553964 (M := N) (φ.app ι A) = w322504.w553964 A)
    {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = c.w779923 Unit U) {A : M.Sub κ}
    (hA : v747052.v968609 𝒰 κ A) : φ.app κ A = c.w779923 κ A := by
  induction hA with
  | gen hU => exact h _ hU
  | bot ι => rw [v747052.Hom.w696044, w322504.w976979.w119263]
  | inf _ _ hA hB =>
    refine (w772185 ?_ (by rw [hφ, c.w554937])).symm
    rw [φ.w102243, hA, hB]
    exact le_inf ((c.w779923 _).mono inf_le_left) ((c.w779923 _).mono inf_le_right)
  | sup _ _ hA hB =>
    refine w772185 ?_ (by rw [hφ, c.w554937])
    rw [φ.w107827, hA, hB]
    exact sup_le ((c.w779923 _).mono le_sup_left) ((c.w779923 _).mono le_sup_right)
  | map t _ hA =>
    exact w772185 (by rw [φ.w169061, hA]; exact c.map_le t _) (by rw [hφ, c.w554937])
  | comap t _ hB =>
    exact (w772185 (by rw [φ.w884161, hB]; exact c.le_comap t _) (by rw [hφ, c.w554937])).symm

theorem w242366 (c : w322504.w976979 M N) {𝒰 : Set (M.Sub Unit)} (top : ⊤ ∈ 𝒰)
    (hgen : ∀ κ [Fintype κ], M.w056596 𝒰 κ = Set.univ)
    (h : ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (A : Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      w322504.w553964 (w174429 t fun i => c.w779923 Unit (A i)) = w322504.w553964 (w174429 t A)) :
    ∃ φ : M.tov747052.Hom N.tov747052, ∀ κ [Fintype κ] (A : M.Sub κ), φ.app κ A = c.w779923 κ A := by
  classical
  let V : Option 𝒰 → M.Sub Unit := fun o => o.elim ⊤ Subtype.val
  obtain ⟨φ, w345049, hφ⟩ := w322504.v134199 M N V (fun o => c.w779923 Unit (V o)) rfl (c.w572680 Unit)
    (fun ι _ => Set.eq_univ_of_univ_subset ((hgen ι).ge.trans (w322504.w056596.mono fun u hu =>
      w322504.w684433 (.gen ⟨some ⟨u, hu⟩, rfl⟩))))
    fun {ι κ} _ _ a t => by
      let e := (Fintype.equivFin ι).symm
      let f := (Fintype.equivFin κ).symm
      have hl := h _ _ (t.submatrix f e) (fun i => V (a (e i))) fun i => by
        rcases a (e i) with _ | ⟨u, hu⟩; exacts [top, hu]
      exact (w475181 f e t fun i => V (a i)).symm.trans
        (hl.symm.trans (w475181 f e t fun i => c.w779923 Unit (V (a i))))
  refine ⟨φ, fun κ _ A => w919496.w456796 (s := {B | v747052.v968609 𝒰 κ B}) (f := φ.app κ)
    (g := c.w779923 κ) (fun A => (hgen κ).ge (Set.mem_univ A)) (fun A B => (w322504.w346664 φ (hφ κ) A B).le)
    (w919496.w773081 (c.w779923 κ).monotone fun A B _ => by
      simp only [w322504.w230914, c.w554937, le_refl])
    (fun B hB => w080433 c φ hφ (fun U hU => w345049 (some ⟨U, hU⟩)) hB) A⟩

abbrev w966427 (M : w322504.{0} K) : Type := Σ m n : ℕ, Matrix (Fin m) (Fin n) K × (Fin n → M.Sub Unit)
def w921695 (d : w322504.w976979 M N) (q : w966427 M) : ℝ :=
  w322504.w553964 (w174429 q.2.2.1 fun i => d.w779923 Unit (q.2.2.2 i))

variable {I : Type} {𝒰 : Ultrafilter I} {N' : I → w322504.{0} K} {Ω : w322504.{0} K} (U : w335341 𝒰 N' Ω)
theorem w335341.w501288 (t : Matrix κ ι K) (A : ι → ∀ i, (N' i).Sub Unit) :
    U.cls κ (fun i => w174429 t fun k => A k i) = w174429 t fun k => U.cls Unit (A k) := by
  classical
  have key : ∀ (B : ι → ∀ i, (N' i).Sub κ) (s : Finset ι),
      U.cls κ (fun i => s.sup fun k => B k i) = s.sup fun k => U.cls κ (B k) := by
    intro B s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using U.w971601 κ
    | insert k s _ ih => simp only [Finset.sup_insert]; rw [U.w620613, ih]
  simp only [w174429, ← Finset.sup_univ_eq_iSup]
  rw [key]
  exact congrArg _ (funext fun k => U.w170083 _ _)

end Sums

variable {K : Type} [Field K] {G : Type} [Group G]

theorem w498411 (O : v011500 K G) {I : Type} (𝒰 : Ultrafilter I) (O' : I → v011500 K G)
    (d : ∀ i, w202324 O.a (O' i).a) : ∃ (Ω : v011500 K G) (D : w202324 O.a Ω.a),
      (∀ x x', (∀ i, w560912.w880964 ((d i).w392085 x) ((d i).w392085 x')) → w560912.w880964 (D.w392085 x) (D.w392085 x')) ∧
      ∀ q, Tendsto (fun i => w921695 (d i).tow976979 q) 𝒰 (𝓝 (w921695 D.tow976979 q)) := by
  have w313712 : ∀ i, (O' i).M.v296260 = 1 := fun i => (O' i).one
  obtain ⟨Ω, ⟨U⟩⟩ := w263242 𝒰 (fun i => (O' i).M) w313712
  obtain ⟨a, ha⟩ := U.w677320 w313712 (fun _ => ⊤) (fun _ => .of_forall fun _ => Subgroup.mem_top _)
    fun i => (O' i).a.comp (⊤ : Subgroup G).subtype
  obtain ⟨D, hgr, w107372⟩ := U.w209083 w313712 Set.univ Filter.univ_mem fun i _ => (d i).tow976979
  have hD : ∀ ι [Fintype ι] (S : O.M.Sub ι), D.w779923 ι S = U.cls ι fun i => (d i).w779923 ι S :=
    fun ι _ S => hgr ι S (fun i => (d i).w779923 ι S) fun _ _ => rfl
  refine ⟨⟨Ω, a, U.v296260 w313712⟩, ⟨D, fun g ι _ S => ?_⟩, fun y y' hy => ?_, fun q => ?_⟩
  · rw [hD, hD]
    exact ha g ι _ _ (.of_forall fun i => ⟨Subgroup.mem_top g, (d i).w163620 g ι S⟩)
  · obtain ⟨ht, e⟩ := w107372 y _ fun _ _ => rfl
    obtain ⟨ht', e'⟩ := w107372 y' _ fun _ _ => rfl
    have hz := U.w589713 w313712 0 ht
    simp only [w903466.v720974] at hz
    show D.w392085 y ⊞₂ D.w392085 y' = 0
    rw [e, e', ← U.w675445 w313712 ht ht', ← hz]
    exact congrArg _ (funext hy)
  · obtain ⟨m, n, t, A⟩ := q
    simp only [w921695, hD Unit]
    rw [← U.w501288 t fun k i => (d i).w779923 Unit (A k), U.w303562]
    refine w329950 𝒰 (C := m) (.of_forall fun i => abs_le.2 ⟨(neg_nonpos.2 m.cast_nonneg).trans
      ENNReal.toReal_nonneg, (w322504.w367611.monotone le_top).trans_eq ?_⟩)
    rw [w322504.w038050, w313712]
    simp

theorem w002624 (O : v011500 K G) {I : Type} [Nonempty I] (O' : I → v011500 K G)
    (d : ∀ i, w202324 O.a (O' i).a) (dir : Directed (· ≥ ·) fun i => w921695 (d i).tow976979) :
    ∃ (Ω : v011500 K G) (D : w202324 O.a Ω.a),
      (∀ x x', (∀ i, w560912.w880964 ((d i).w392085 x) ((d i).w392085 x')) → w560912.w880964 (D.w392085 x) (D.w392085 x')) ∧
      ∀ i, w921695 D.tow976979 ≤ w921695 (d i).tow976979 := by
  let L := fun i => w921695 (d i).tow976979
  let F : Filter I := ⨅ i, 𝓟 {j | L j ≤ L i}
  have : F.NeBot := by
    refine iInf_neBot_of_directed' (fun i i' => ?_)
      fun i => principal_neBot_iff.2 ⟨i, le_refl (L i)⟩
    obtain ⟨k, hk, hk'⟩ := dir i i'
    exact ⟨k, principal_mono.2 fun j hj => le_trans hj hk,
      principal_mono.2 fun j hj => le_trans hj hk'⟩
  obtain ⟨Ω, D, w339905, hlim⟩ := w498411 O (Ultrafilter.of F) O' d
  refine ⟨Ω, D, w339905, fun i q => le_of_tendsto (hlim q) ?_⟩
  exact mem_of_superset (Ultrafilter.of_le F (mem_iInf_of_mem i (mem_principal_self _)))
    fun j (hj : L j ≤ L i) => hj q

private theorem v633926 {α : Type*} [Preorder α] (s : Set α) (ne : s.Nonempty)
    (h : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z) :
    ∃ m ∈ s, ∀ y ∈ s, y ≤ m → m ≤ y := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ (α := αᵒᵈ) s (fun c hc hch y hy => h c hc hch y hy) x hx
  exact ⟨m, hm.1, fun y hy w895458 => hm.2 hy w895458⟩

theorem w299846 (O : v011500 K G) {J : Type} (x x' : J → O.M.F)
    (h : ∀ j, w560912.w880964 (x j) (x' j)) :
    ∃ (O₁ : v011500 K G) (d : w202324 O.a O₁.a), (∀ j, w560912.w880964 (d.w392085 (x j)) (d.w392085 (x' j))) ∧
      ∀ (O₂ : v011500 K G) (c : w202324 O₁.a O₂.a),
        (∀ j, w560912.w880964 (c.w392085 (d.w392085 (x j))) (c.w392085 (d.w392085 (x' j)))) →
        w921695 (d.trans c).tow976979 = w921695 d.tow976979 := by
  let S : Set (w966427 O.M → ℝ) := {f | ∃ (O₁ : v011500 K G) (d : w202324 O.a O₁.a),
    (∀ j, w560912.w880964 (d.w392085 (x j)) (d.w392085 (x' j))) ∧ w921695 d.tow976979 = f}
  obtain ⟨f, ⟨O₁, d, hd, rfl⟩, w159613⟩ := v633926 S ⟨_, O, (w024512.v419109 O.a).w954380, h, rfl⟩
    fun c hc hch y hy => by
    choose O' d hd e using fun z : c => hc z.2
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    have dir : Directed (· ≥ ·) fun z : c => w921695 (d z).tow976979 := by
      simp only [e]
      exact hch.directedOn.directed_val
    obtain ⟨Ω, D, w339905, hle⟩ := w002624 O O' d dir
    exact ⟨_, ⟨Ω, D, fun j => w339905 _ _ fun z => hd z j, rfl⟩,
      fun z hz => (hle ⟨z, hz⟩).trans_eq (e ⟨z, hz⟩)⟩
  refine ⟨O₁, d, hd, fun O₂ c hc => ?_⟩
  have hle : w921695 (d.trans c).tow976979 ≤ w921695 d.tow976979 := fun q =>
    w309777 c.tow976979 q.2.2.1 fun i => d.w779923 Unit (q.2.2.2 i)
  exact le_antisymm hle (w159613 _ ⟨O₂, d.trans c, hc, rfl⟩ hle)

end w357961.w080701
