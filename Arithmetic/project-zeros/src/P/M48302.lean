module
public import P.M52545
public import P.M74183
import P.M11781
import P.M42762
import P.M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w126139

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466

theorem w005319 {m g j b : ℕ} (hg : g < m) (hj : j < b / m) : g + m * j < b := by
  have h1 : m * (j + 1) ≤ m * (b / m) := Nat.mul_le_mul_left m hj
  have h2 : m * (b / m) ≤ b := Nat.mul_div_le b m
  nlinarith

theorem w131623 {Pl Γ : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Γ] {q : Pl → ℕ} [∀ π, NeZero (q π)]
    (m : ℕ) [NeZero m] (γ : Pl → ZMod m) :
    Fintype.card Γ * ∏ π, (q π / m) ≤
      Fintype.card {a : (∀ π, ZMod (q π)) × Γ // (fun π => (((a.1 π).val : ℕ) : ZMod m)) = γ} := by
  classical
  let g : Γ × (∀ π, Fin (q π / m)) →
      {a : (∀ π, ZMod (q π)) × Γ // (fun π => (((a.1 π).val : ℕ) : ZMod m)) = γ} :=
    fun x => ⟨(fun π => (((γ π).val + m * (x.2 π : ℕ) : ℕ) : ZMod (q π)), x.1), by
      funext π
      have hlt : (γ π).val + m * (x.2 π : ℕ) < q π := w005319 (ZMod.val_lt _) (x.2 π).2
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      push_cast
      simp [ZMod.natCast_self, ZMod.natCast_zmod_val]⟩
  have hg : Function.Injective g := by
    rintro ⟨y, j⟩ ⟨y', j'⟩ h
    simp only [g, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext h2 (funext fun π => ?_)
    have e := congrArg ZMod.val (congrFun h1 π)
    have hlt := w005319 (ZMod.val_lt (γ π)) (j π).2
    have hlt' := w005319 (ZMod.val_lt (γ π)) (j' π).2
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] at e
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel e))
  have := Fintype.card_le_of_injective g hg
  simpa [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin] using this

theorem w649879 {ι : Type} (s : Finset ι) (a b : ι → ℝ) (w055743 : ∀ i ∈ s, 0 ≤ b i)
    (hb1 : ∀ i ∈ s, b i ≤ 1) (hab : ∀ i ∈ s, 1 - a i ≤ b i) : 1 - ∏ i ∈ s, b i ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have ih' := ih (fun i hi => w055743 i (Finset.mem_insert_of_mem hi)) (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hab i (Finset.mem_insert_of_mem hi))
    have hP1 : ∏ i ∈ s, b i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => w055743 i (Finset.mem_insert_of_mem hi)) (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
    have hbj := hab j (Finset.mem_insert_self j s)
    have w469597 := hb1 j (Finset.mem_insert_self j s)
    have hc := mul_le_mul_of_nonneg_left hP1 (sub_nonneg.mpr w469597)
    nlinarith

theorem w353075 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B :=
  measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem w857405 {K : Type} [Field K] (W : w058570 K) {Pl Γ : Type} [Fintype Pl] [DecidableEq Pl]
    [Fintype Γ] [Nonempty Γ] {q : Pl → ℕ} [∀ π, NeZero (q π)] (m : ℕ) [NeZero m] (X : w131897 → ∀ π, ZMod (q π))
    (Y : w131897 → Γ) (h : w369767 (v908891 X Y)) {τ L : ℝ} (hτ : ∑ π, (m : ℝ) / q π ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hL : Real.log (Fintype.card ((∀ π, ZMod (q π)) × Γ)) ≤ L) :
    ∃ (k : ℕ) (R : w131897 → Fin k), Loc R ∧
      dist (w851296 W (v908891 X Y)) (w851296 W (fun o π => (((X o π).val : ℕ) : ZMod m)) ⊞₂ w851296 W R) ≤ 4 * w176568 τ L := by
  classical
  let f : (∀ π, ZMod (q π)) × Γ → (∀ π : Pl, ZMod m) := fun a π => (((a.1 π).val : ℕ) : ZMod m)
  have w190203 : ∀ π, (0 : ℝ) < q π := fun π => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q π))
  have w155656 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have w125084 : ∀ π, (m : ℝ) / q π ≤ 1 / 2 := fun π =>
    ((Finset.single_le_sum (f := fun π => (m : ℝ) / q π) (fun i _ => by positivity) (Finset.mem_univ π)).trans
      hτ).trans hτ2
  have w091341 : ∀ π, 2 * m ≤ q π := by
    intro π
    have h1 := w125084 π
    rw [div_le_iff₀ (w190203 π)] at h1
    have h2 : (2 * m : ℝ) ≤ q π := by linarith only [h1]
    exact_mod_cast h2
  have w157548 : ∀ π, 1 ≤ q π / m := fun π =>
    (Nat.le_div_iff_mul_le w155656).mpr (by have := w091341 π; omega)
  set k : ℕ := Fintype.card Γ * ∏ π, (q π / m) with hk
  have w578897 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero Fintype.card_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun π _ => by have := w157548 π; omega))
  haveI : Nonempty (Fin k) := ⟨⟨0, w578897⟩⟩
  obtain ⟨ψ, hψ, w167712⟩ := w920300.v307400.w272139.w160285 f k
    (fun γ => by convert w131623 (Γ := Γ) (q := q) m γ using 1)
  obtain ⟨V, hV, w517667⟩ := w920300.v307400.w272139.w205393 ψ hψ h
  have hpr := w920300.v307400.w272139.w786430 ψ hψ h
  have hb : ∀ π, 1 - (m : ℝ) / q π ≤ (m : ℝ) * ((q π / m : ℕ) : ℝ) / q π := by
    intro π
    have h1 : (q π : ℝ) < m * (((q π / m : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ (q π) w155656
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (w190203 π)]
    linarith only [h1]
  have hb1 : ∀ π, (m : ℝ) * ((q π / m : ℕ) : ℝ) / q π ≤ 1 := fun π =>
    (div_le_one (w190203 π)).mpr (by exact_mod_cast Nat.mul_div_le (q π) m)
  have w502249 : (Fintype.card ((∀ π : Pl, ZMod m) × Fin k) : ℝ) / Fintype.card ((∀ π, ZMod (q π)) × Γ) =
      ∏ π, ((m : ℝ) * ((q π / m : ℕ) : ℝ) / q π) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, Fintype.card_fin, hk]
    simp only [ZMod.card]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
    have hQ : (0 : ℝ) < ∏ π, (q π : ℝ) := Finset.prod_pos fun π _ => w190203 π
    field_simp
  have w176569 : v780494 (fun ω => v908891 X Y ω ∉ Set.range ψ) ≤ τ := by
    rw [hpr, w502249]
    exact (w649879 Finset.univ _ _ (fun π _ => by positivity) (fun π _ => hb1 π)
      (fun π _ => hb π)).trans hτ
  obtain ⟨w721042, w315701, hI⟩ := w357961.w080701.w352282.w477848 hV
  refine ⟨k, Prod.snd ∘ V, w315701.1, ?_⟩
  have w168011 : Loc X := Loc.w966344 h.1 (w918754 X Y)
  have w110546 : dist (w851296 W (v908891 X Y)) (w851296 W (ψ ∘ V)) ≤ 2 * w176568 τ L := by
    refine w545772 W h.1 (Loc.comp hV.1 ψ) ((w353075 ?_).trans w176569) hτ2 hL
    intro ω w713276 hmem
    exact w713276 (w517667 ω hmem).symm
  have hcM : Fintype.card (∀ π : Pl, ZMod m) ≤ Fintype.card ((∀ π, ZMod (q π)) × Γ) := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    simp only [ZMod.card]
    calc ∏ w423293 : Pl, m ≤ ∏ π, q π := Finset.prod_le_prod fun π _ => by
            have := w091341 π; omega
      _ ≤ (∏ π, q π) * Fintype.card Γ := Nat.le_mul_of_pos_right _ Fintype.card_pos
  have w944725 : Real.log (Fintype.card (∀ π : Pl, ZMod m)) ≤ L :=
    (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hcM)).trans hL
  have w469865 : dist (w851296 W (Prod.fst ∘ V)) (w851296 W (fun o π => (((X o π).val : ℕ) : ZMod m))) ≤ 2 * w176568 τ L := by
    refine w545772 W w721042.1 (Loc.comp w168011 fun x π => (((x π).val : ℕ) : ZMod m))
      ((w353075 ?_).trans w176569) hτ2 w944725
    intro ω w713276 hmem
    apply w713276
    have e1 := w167712 (V ω)
    rw [w517667 ω hmem] at e1
    exact e1.symm
  have w251723 : w851296 W (ψ ∘ V) = w851296 W (Prod.fst ∘ V) ⊞₂ w851296 W (Prod.snd ∘ V) := by
    rw [w715882 (W := W) (Z := ψ ∘ V) (Z' := V) (w733382 V ψ) (fun ω ω' e => hψ e)]
    exact (w878789 (W := W) hI).1
  calc dist (w851296 W (v908891 X Y)) (w851296 W (fun o π => (((X o π).val : ℕ) : ZMod m)) ⊞₂ w851296 W (Prod.snd ∘ V))
      ≤ dist (w851296 W (v908891 X Y)) (w851296 W (ψ ∘ V)) +
          dist (w851296 W (ψ ∘ V)) (w851296 W (fun o π => (((X o π).val : ℕ) : ZMod m)) ⊞₂ w851296 W (Prod.snd ∘ V)) :=
        dist_triangle _ _ _
    _ ≤ 2 * w176568 τ L + (2 * w176568 τ L + 0) := by
        refine add_le_add w110546 ?_
        rw [w251723]
        refine (w357961.w903466.w933315 _ _ _ _).trans (add_le_add w469865 ?_)
        rw [dist_self]
    _ = 4 * w176568 τ L := by ring

end w920300.v307400.w126139
