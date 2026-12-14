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

abbrev w174429 (t : Matrix κ ι K) (A : ι → M.Sub Unit) : M.Sub κ := ⨆ i, v747052.Sub.v345744 (fun k => t k i) (A i)

omit [Fintype ι] in
theorem w309777 (c : w322504.w976979 M N) (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    w322504.w553964 (w174429 t fun i => c.w779923 Unit (A i)) ≤ w322504.w553964 (w174429 t A) := by
  rw [← c.w554937 κ]
  exact w322504.w367611.monotone (iSup_le fun i => (c.map_le _ _).trans ((c.w779923 κ).mono (le_iSup_of_le i le_rfl)))

omit [Fintype ι] in
theorem w475181 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (r : κ' ≃ κ) (s : ι' ≃ ι) (t : Matrix κ ι K)
    (A : ι → M.Sub Unit) : w322504.w553964 (w174429 (t.submatrix r s) (A ∘ s)) = w322504.w553964 (w174429 t A) := by
  classical
  have ker : v747052.Sub.v663963 (w051120 K r) (⊥ : M.Sub κ') = ⊥ :=
    v747052.Sub.v751309 (s := w051120 K r.symm) (by ext i j; simp [w079189, w051120, Matrix.one_apply, eq_comm])
  rw [w322504.w361357 (w051120 K r) (w174429 t A), ker, inf_bot_eq, w322504.w629957, add_zero]
  congr 1
  rw [w174429, w174429, ← s.iSup_comp, ← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup,
    Finset.apply_sup_eq_sup_comp (v747052.Sub.map (w051120 K r)) (v747052.Sub.v732127 _) (v747052.Sub.v985778 _)]
  refine congrArg _ (funext fun i => ?_)
  rw [Function.comp_apply, Function.comp_apply, v747052.Sub.w818639]
  congr 1
  funext k
  simp [w051120, Matrix.mulVec, dotProduct]

theorem w080433 (c : w322504.w976979 M N) (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ ι [Fintype ι] (A : M.Sub ι), w322504.w553964 (M := N) (φ.app ι A) = w322504.w553964 A) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, φ.app Unit U = c.w779923 Unit U) {A : M.Sub κ} (hA : v747052.v968609 𝒰 κ A) : φ.app κ A = c.w779923 κ A := by
  have of_le : ∀ {ι} [Fintype ι] {A : M.Sub ι}, φ.app ι A ≤ c.w779923 ι A → φ.app ι A = c.w779923 ι A :=
    fun h => w919496.w088851 (L := N.Sub _) h ((c.w554937 _ _).trans (hφ _ _).symm).le
  have w358285 : ∀ {ι} [Fintype ι] {A : M.Sub ι}, c.w779923 ι A ≤ φ.app ι A → φ.app ι A = c.w779923 ι A :=
    fun h => (w919496.w088851 (L := N.Sub _) h ((hφ _ _).trans (c.w554937 _ _).symm).le).symm
  induction hA with
  | gen hU => exact h _ hU
  | bot => exact of_le (by rw [φ.w696044]; exact bot_le)
  | inf _ _ x y => exact w358285 (by rw [φ.w102243, x, y]; exact (c.w779923 _).mono.map_inf_le _ _)
  | sup _ _ x y => exact of_le (by rw [φ.w107827, x, y]; exact (c.w779923 _).mono.le_map_sup _ _)
  | map t _ x => exact of_le (by rw [φ.w169061, x]; exact c.map_le t _)
  | comap t _ x => exact w358285 (by rw [φ.w884161, x]; exact c.le_comap t _)

theorem w242366 (c : w322504.w976979 M N) {𝒰 : Set (M.Sub Unit)} (top : ⊤ ∈ 𝒰)
    (hgen : ∀ κ [Fintype κ], M.w056596 𝒰 κ = Set.univ)
    (h : ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (A : Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      w322504.w553964 (w174429 t fun i => c.w779923 Unit (A i)) = w322504.w553964 (w174429 t A)) :
    ∃ φ : M.tov747052.Hom N.tov747052, ∀ κ [Fintype κ] (A : M.Sub κ), φ.app κ A = c.w779923 κ A := by
  let U : Option 𝒰 → M.Sub Unit := fun x => x.elim ⊤ Subtype.val
  have hU : Set.range U = 𝒰 := Set.Subset.antisymm
    (Set.range_subset_iff.2 fun x => by cases x with | none => exact top | some x => exact x.2)
    fun A hA => ⟨some ⟨A, hA⟩, rfl⟩
  obtain ⟨φ, hφ, w553964⟩ := w322504.v134199 M N U (fun x => c.w779923 Unit (U x)) rfl (c.w572680 Unit)
    (by rw [hU]; exact hgen) fun {ι κ} _ _ x t => by
      rw [← w475181 (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t,
        ← w475181 (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t]
      exact (h _ _ _ _ fun i => hU ▸ Set.mem_range_self _).symm
  refine ⟨φ, fun κ _ => w919496.w456796 (L := M.Sub κ) (L' := N.Sub κ) (s := {A | v747052.v968609 𝒰 κ A})
    (fun A => (hgen κ).ge (Set.mem_univ A)) (fun A B => (w322504.w346664 φ (w553964 κ) A B).le)
    (w919496.w446086 (c.w779923 κ).mono (c.w554937 κ)) fun A hA => w080433 c φ w553964 (fun V hV => ?_) hA⟩
  exact hφ (some ⟨V, hV⟩)

abbrev w966427 (M : w322504.{0} K) : Type := Σ m n : ℕ, Matrix (Fin m) (Fin n) K × (Fin n → M.Sub Unit)
def w921695 (d : w322504.w976979 M N) (q : w966427 M) : ℝ := w322504.w553964 (w174429 q.2.2.1 fun i => d.w779923 Unit (q.2.2.2 i))

variable {I : Type} {𝒰 : Ultrafilter I} {N' : I → w322504.{0} K} {Ω : w322504.{0} K} (U : w335341 𝒰 N' Ω)
theorem w335341.w501288 (t : Matrix κ ι K) (A : ι → ∀ i, (N' i).Sub Unit) :
    U.cls κ (fun i => w174429 t fun k => A k i) = w174429 t fun k => U.cls Unit (A k) := by
  have bot : U.cls κ ⊥ = ⊥ := by
    have := U.w170083 (0 : Matrix κ κ K) ⊥
    simp only [v747052.Sub.w679744] at this
    exact this
  have := Finset.apply_sup_eq_sup_comp (s := Finset.univ) (f := fun k i => v747052.Sub.v345744 (fun l => t l k) (A k i))
    (U.cls κ) (U.w620613 κ) bot
  rw [Finset.sup_univ_eq_iSup, Finset.sup_univ_eq_iSup] at this
  refine (congrArg _ (funext fun i => (iSup_apply ..).symm)).trans (this.trans ?_)
  exact iSup_congr fun k => U.w170083 _ _
end Sums

variable {K : Type} [Field K] {G : Type} [Group G]

theorem w498411 (O : v011500 K G) {I : Type} (𝒰 : Ultrafilter I) (O' : I → v011500 K G)
    (d : ∀ i, w202324 O.a (O' i).a) : ∃ (Ω : v011500 K G) (D : w202324 O.a Ω.a),
      (∀ x x', (∀ i, w560912.w880964 ((d i).w392085 x) ((d i).w392085 x')) → w560912.w880964 (D.w392085 x) (D.w392085 x')) ∧
      ∀ q, Tendsto (fun i => w921695 (d i).tow976979 q) 𝒰 (𝓝 (w921695 D.tow976979 q)) := by
  have one := fun i => (O' i).one
  obtain ⟨Ω, ⟨U⟩⟩ := w263242 𝒰 (fun i => (O' i).M) one
  obtain ⟨a, ha⟩ := U.w677320 one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O' i).a.comp (Subgroup.subtype ⊤)
  obtain ⟨D, w779923, w392085⟩ := U.w209083 one Set.univ univ_mem fun i _ => (d i).tow976979
  have w797981 : ∀ κ [Fintype κ] S, D.w779923 κ S = U.cls κ fun i => (d i).w779923 κ S := fun κ _ S => w779923 κ S _ fun _ _ => rfl
  refine ⟨⟨Ω, a, U.v296260 one⟩, ⟨D, fun g κ _ S => ?_⟩, fun x x' w224517 => ?_, fun q => ?_⟩
  · rw [w797981, w797981]
    exact ha g κ _ _ (.of_forall fun i => ⟨trivial, (d i).w163620 g κ S⟩)
  · obtain ⟨w370229, ex⟩ := w392085 x (fun i => (d i).w392085 x) fun _ _ => rfl
    obtain ⟨w502952, ex'⟩ := w392085 x' (fun i => (d i).w392085 x') fun _ _ => rfl
    have zero := U.w589713 one 0 w370229
    simp only [w903466.v720974] at zero
    change D.w392085 x ⊞₂ D.w392085 x' = 0
    rw [ex, ex', ← U.w675445 one w370229 w502952, ← zero]
    exact congrArg _ (funext w224517)
  · have e : w921695 D q = w973788 𝒰 fun i => w921695 (d i).tow976979 q := by
      simp only [w921695, w797981]
      rw [← U.w501288, U.w303562]
    rw [e]
    refine w329950 𝒰 (C := w322504.w553964 (w174429 q.2.2.1 q.2.2.2)) (.of_forall fun i => ?_)
    rw [abs_of_nonneg (show 0 ≤ w921695 (d i).tow976979 q from ENNReal.toReal_nonneg)]
    exact w309777 _ _ _

theorem w002624 (O : v011500 K G) {I : Type} [Nonempty I] (O' : I → v011500 K G) (d : ∀ i, w202324 O.a (O' i).a)
    (dir : Directed (· ≥ ·) fun i => w921695 (d i).tow976979) : ∃ (Ω : v011500 K G) (D : w202324 O.a Ω.a),
      (∀ x x', (∀ i, w560912.w880964 ((d i).w392085 x) ((d i).w392085 x')) → w560912.w880964 (D.w392085 x) (D.w392085 x')) ∧
      ∀ i, w921695 D.tow976979 ≤ w921695 (d i).tow976979 := by
  let _ : Preorder I := .lift fun i => w921695 (d i).tow976979
  have : IsCodirectedOrder I := ⟨dir⟩
  obtain ⟨Ω, D, w224517, lim⟩ := w498411 O (Ultrafilter.of atBot) O' d
  refine ⟨Ω, D, w224517, fun i q => le_of_tendsto (lim q) ?_⟩
  exact ((eventually_le_atBot i).filter_mono (Ultrafilter.of_le _)).mono fun k hk => hk q

private theorem v633926 {α : Type*} [Preorder α] (s : Set α) (ne : s.Nonempty)
    (h : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z) : ∃ m ∈ s, ∀ y ∈ s, y ≤ m → m ≤ y :=
  let ⟨m, _, hm⟩ := zorn_le_nonempty₀ (α := αᵒᵈ) s h _ ne.some_mem
  ⟨m, hm.1, fun _ hy => hm.2 hy⟩

theorem w299846 (O : v011500 K G) {J : Type} (x x' : J → O.M.F) (h : ∀ j, w560912.w880964 (x j) (x' j)) :
    ∃ (O₁ : v011500 K G) (d : w202324 O.a O₁.a), (∀ j, w560912.w880964 (d.w392085 (x j)) (d.w392085 (x' j))) ∧
      ∀ (O₂ : v011500 K G) (c : w202324 O₁.a O₂.a), (∀ j, w560912.w880964 (c.w392085 (d.w392085 (x j))) (c.w392085 (d.w392085 (x' j)))) →
        w921695 (d.trans c).tow976979 = w921695 d.tow976979 := by
  let s : Set (w966427 O.M → ℝ) := {r | ∃ (O₁ : v011500 K G) (d : w202324 O.a O₁.a),
    (∀ j, w560912.w880964 (d.w392085 (x j)) (d.w392085 (x' j))) ∧ w921695 d.tow976979 = r}
  have chain : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z := fun c hs hc y hy => by
    choose O' d hd e using fun i : c => hs i.2
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨Ω, D, w224517, le⟩ := w002624 O O' d (by simpa only [e] using hc.directedOn.directed_val)
    exact ⟨_, ⟨Ω, D, fun j => w224517 _ _ fun i => hd i j, rfl⟩, fun z hz => (le ⟨z, hz⟩).trans_eq (e _)⟩
  obtain ⟨_, ⟨O₁, d, hd, rfl⟩, min⟩ := v633926 s ⟨_, O, (w024512.v419109 O.a).w954380, h, rfl⟩ chain
  refine ⟨O₁, d, hd, fun O₂ c hc => ?_⟩
  have le : w921695 (d.trans c).tow976979 ≤ w921695 d.tow976979 := fun q => w309777 c.tow976979 _ _
  exact le_antisymm le (min _ ⟨O₂, d.trans c, hc, rfl⟩ le)

end w357961.w080701
